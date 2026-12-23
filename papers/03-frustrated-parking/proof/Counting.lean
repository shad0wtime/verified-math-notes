import Parking
import BlockProduct

/-!
# Counting the finite choices in the physical frustrated-parking cut

Counts actual sublayouts, not a recursively postulated number of subsets.
Coordinates are lists of natural numbers, checked exhaustive and duplicate-free.
The weighted sum over the spare initial occupancy is the exact prefix-sum
operator used by `BlockProduct.peel`. Only Lean's bundled standard library.
-/
namespace FrustratedParking.Counting

open BlockProduct

/-- Count k-position sublists of the given actual road. No distinctness
hypothesis is needed for the length identity; if the road has distinct labels,
`layouts_nodup` and `layouts_spec` say that each k-subset occurs exactly once. -/
theorem layouts_length (k : Nat) (road : Street) :
    (layouts k road).length = binom road.length k := by
  induction road generalizing k with
  | nil => cases k <;> rfl
  | cons a road ih =>
    cases k with
    | zero =>
      have e : (sublayouts road).filter (fun _ => false) = [] := by simp
      simpa [layouts,sublayouts,List.filter_map,Function.comp_def,binom,e] using ih 0
    | succ k =>
      have e : (layouts k road).length + (layouts (k+1) road).length =
          binom road.length k + binom road.length (k+1) := by rw [ih k,ih (k+1)]
      simpa [layouts,sublayouts,List.filter_map,Function.comp_def,binom,Nat.add_comm] using e

private theorem reverse_range (h : Nat) :
    (List.range (h+1)).reverse = (List.range (h+1)).map (h - ·) := by
  conv => lhs; rw [List.range_eq_range',List.reverse_range']
  simp

/-- Lists of t nonnegative free coordinates with sum at most h. The
coordinates are stored in driver order. The unused occupancy is h - sum. -/
def coords : Nat → Nat → List Street
  | 0,_ => [[]]
  | t+1,h => extend (List.range (h+1)).reverse (fun d => coords t (h-d))

theorem coords_spec (t h : Nat) (gs : Street) :
    gs ∈ coords t h ↔ gs.length = t ∧ gs.sum ≤ h := by
  induction t generalizing h gs with
  | zero => cases gs <;> simp [coords]
  | succ t ih =>
    cases gs with
    | nil => simp [coords]
    | cons d gs => simp [coords,List.mem_range,ih]; omega

theorem coords_nodup (t h : Nat) : (coords t h).Nodup := by
  induction t generalizing h with
  | zero => simp [coords]
  | succ t ih =>
    exact extend_nodup (List.pairwise_reverse.mpr (List.nodup_range.imp (fun ne => Ne.symm ne)))
      (fun d _ => ih (h-d))

private theorem range_prefix (f : Nat → Nat) (h : Nat) :
    total (List.range (h+1)) f = prefixSum f h := by
  induction h with
  | zero => simp [total,prefixSum]
  | succ h ih =>
    rw [List.range_succ,total_append,ih]
    simp [total,prefixSum]

/-- Any tail weight, not only `peel`, may depend on the unused occupancy;
the finite sum over each permissible coordinate vector once is exactly the
arithmetic iterated prefix sum. -/
theorem coords_weight (t h : Nat) (f : Nat → Nat) :
    total (coords t h) (fun gs => f (h-gs.sum)) = allocate t f h := by
  induction t generalizing h with
  | zero => simp [coords,total,allocate]
  | succ t ih =>
    rw [coords,total_extend,reverse_range,total_map,allocate,← range_prefix]
    apply total_congr
    intro j hj
    have le : j ≤ h := by have := List.mem_range.mp hj; omega
    rw [Nat.sub_sub_self le,← ih j]
    apply total_congr
    intro gs hg
    have small := ((coords_spec t j gs).mp hg).2
    simp only [List.sum_cons]
    congr 1
    omega

theorem total_const {α : Type} (xs : List α) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs <;> simp_all [total,Nat.succ_mul,Nat.add_comm]

/-- Cardinality of the bounded coordinate space, including t = 0 and h = 0. -/
theorem coords_length (t h : Nat) :
    (coords t h).length = binom (t+h) h := by
  calc
    _ = total (coords t h) (fun _ => 1) := by simp [total_const]
    _ = allocate t (fun _ => 1) h := coords_weight t h (fun _ => 1)
    _ = rect t h := by simpa [rect] using allocate_rect 0 t 1 h
    _ = _ := rect_binom t h

/-- Lists of exactly t free coordinates whose sum is exactly h. For a
nonempty list the first coordinate is the unique completion of its tail. -/
def exactCoords : Nat → Nat → List Street
  | 0,h => if h = 0 then [[]] else []
  | t+1,h => (coords t h).map (fun gs => (h-gs.sum)::gs)

theorem exactCoords_spec (t h : Nat) (gs : Street) :
    gs ∈ exactCoords t h ↔ gs.length = t ∧ gs.sum = h := by
  cases t with
  | zero => cases gs <;> by_cases e : h = 0 <;> simp_all [exactCoords,eq_comm]
  | succ t =>
    cases gs with
    | nil => simp [exactCoords]
    | cons d gs =>
      simp [exactCoords,coords_spec]
      omega

theorem exactCoords_nodup (t h : Nat) : (exactCoords t h).Nodup := by
  cases t with
  | zero => by_cases e : h = 0 <;> simp [exactCoords,e]
  | succ t => exact (coords_nodup t h).map _ (fun _ _ ne eq => ne (List.cons.inj eq).2)

theorem exactCoords_zero (h : Nat) :
    (exactCoords 0 h).length = if h = 0 then 1 else 0 := by
  by_cases e : h = 0 <;> simp [exactCoords,e]

theorem exactCoords_succ (t h : Nat) :
    (exactCoords (t+1) h).length = binom (t+h) h := by
  simp [exactCoords,coords_length]


/-- The special k-subset factor when the tail street has j+k occupied slots. -/
theorem rect_comm (k j : Nat) : rect k j = rect j k := by
  induction k generalizing j with
  | zero => simp [rect]
  | succ k ih =>
    induction j with
    | zero => rw [rect_zero_right]; rfl
    | succ j ij => rw [rect_pascal,rect_pascal,ij,ih]; omega

theorem layouts_rect (k j : Nat) (occupied : Street) (size : occupied.length = k+j) :
    (layouts k occupied).length = rect k j := by
  rw [layouts_length,size,Nat.add_comm,← rect_binom,rect_comm]

/-- The finite (dependent) product of actual lists; the value in the first
list tags every element of its fibre in the second list. -/
def sigmaEnum {α β : Type} (xs : List α) (ys : α → List β) : List (α × β) :=
  xs.flatMap (fun a => (ys a).map (a,·))

theorem sigmaEnum_spec {α β : Type} (xs : List α) (ys : α → List β) (a : α) (b : β) :
    (a,b) ∈ sigmaEnum xs ys ↔ a ∈ xs ∧ b ∈ ys a := by
  simp [sigmaEnum]

theorem sigmaEnum_nodup {α β : Type} (xs : List α) (ys : α → List β)
    (nd : xs.Nodup) (ndY : ∀ a ∈ xs, (ys a).Nodup) : (sigmaEnum xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    exact (ndY a ha).map _ (fun _ _ ne h => ne (Prod.mk.inj h).2)
  · apply nd.imp
    intro a b ne x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact fun e => ne (Prod.mk.inj e).1

theorem sigmaEnum_length {α β : Type} (xs : List α) (ys : α → List β) :
    (sigmaEnum xs ys).length = total xs (fun a => (ys a).length) := by
  induction xs <;> simp_all [sigmaEnum,total]

/-- Explicit right-hand objects of one cut. `tail H` is the list of admissible
tail configurations with H occupied positions. For each vector g this
enumeration uses H = k + h - sum(g) (parenthesized k+(h-sum(g))). -/
def codes {α : Type} (k t h : Nat) (tail : Nat → List α) (occupied : Nat → α → Street) :
    List (Street × α × Street) :=
  sigmaEnum (coords t h) (fun gs =>
    let H := k+(h-gs.sum)
    sigmaEnum (tail H) (fun a => layouts k (occupied H a)))

theorem codes_spec {α : Type} (k t h : Nat) (tail : Nat → List α)
    (occupied : Nat → α → Street) (gs : Street) (a : α) (sel : Street) :
    (gs,a,sel) ∈ codes k t h tail occupied ↔
      gs.length = t ∧ gs.sum ≤ h ∧ a ∈ tail (k+(h-gs.sum)) ∧
        sel.Sublist (occupied (k+(h-gs.sum)) a) ∧ sel.length = k := by
  simp [codes,sigmaEnum_spec,coords_spec,layouts_spec,and_assoc]

theorem codes_nodup {α : Type} (k t h : Nat) (tail : Nat → List α)
    (occupied : Nat → α → Street) (ndTail : ∀ H, (tail H).Nodup)
    (ndOccupied : ∀ H a, a ∈ tail H → (occupied H a).Nodup) :
    (codes k t h tail occupied).Nodup := by
  apply sigmaEnum_nodup _ _ (coords_nodup _ _)
  intro gs _
  apply sigmaEnum_nodup _ _ (ndTail _)
  intro a ha
  exact layouts_nodup _ _ (ndOccupied _ _ ha)

/-- Cardinality of the actual finite triples in a cut. There is no assumption
on tail counts or the compact binomial law. Distinctness is unnecessary for
this length equality, and is certified by `codes_nodup` for distinct inputs. -/
theorem codes_length {α : Type} (k t h : Nat) (tail : Nat → List α)
    (occupied : Nat → α → Street)
    (size : ∀ H a, a ∈ tail H → (occupied H a).length = H) :
    (codes k t h tail occupied).length =
      allocate t (fun j => rect k j * (tail (k+j)).length) h := by
  rw [codes,sigmaEnum_length,← coords_weight]
  apply total_congr
  intro gs _
  let j := h-gs.sum
  change (sigmaEnum (tail (k+j)) _).length = rect k j * (tail (k+j)).length
  rw [sigmaEnum_length]
  calc
    _ = total (tail (k+j)) (fun _ => rect k j) := by
      apply total_congr
      intro a ha
      exact layouts_rect k j _ (size _ _ ha)
    _ = _ := by rw [total_const,Nat.mul_comm]

/-- The one-block step with the paper's explicit choice of marked subset and
an arbitrary numerical tail weight. This speaks directly to the `peel` input. -/
theorem peel_as_coordinates (b : Block) (bs : List Block) (h : Nat) :
    peel (b::bs) h =
      total (coords b.free h) (fun gs =>
        binom (b.k+(h-gs.sum)) b.k * peel bs (b.k+(h-gs.sum))) := by
  rw [peel,← coords_weight]
  apply total_congr
  intro gs _
  rw [rect_comm b.k (h-gs.sum),rect_binom,Nat.add_comm (h-gs.sum) b.k]

/-- Finite-cardinality transport stated for partial encoders/decoders: a
relation restricting to a bijection on two duplicate-free lists suffices.
In particular one need not extend a physical cut to illegal configurations. -/
theorem length_transport_of_relation {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (ys : List β) (dx : xs.Nodup) (dy : ys.Nodup)
    (r : α → β → Prop) [DecidableRel r]
    (fromX : ∀ a ∈ xs, ∃ b ∈ ys, r a b ∧ ∀ z ∈ ys, r a z → z=b)
    (fromY : ∀ b ∈ ys, ∃ a ∈ xs, r a b ∧ ∀ z ∈ xs, r z b → z=a) :
    xs.length = ys.length := by
  calc
    _ = total xs (fun a => total ys (fun b => if r a b then 1 else 0)) := by
      rw [← Nat.mul_one xs.length,← total_const]
      apply total_congr
      intro a ha
      obtain ⟨b,hb,related,unique⟩ := fromX a ha
      have onY : total ys (fun z => if r a z then 1 else 0) =
                 total ys (fun z => if b=z then 1 else 0) := by
        apply total_congr
        intro z hz
        by_cases q : r a z
        · simp [unique z hz q,related]
        · have ne : b ≠ z := fun e => q (e ▸ related)
          simp [q,ne]
      rw [onY,total_single _ dy b (fun _ => 1)]
      simp [hb]
    _ = total ys (fun b => total xs (fun a => if r a b then 1 else 0)) := total_swap _ _ _
    _ = ys.length := by
      rw [← Nat.mul_one ys.length,← total_const]
      apply total_congr
      intro b hb
      obtain ⟨a,ha,related,unique⟩ := fromY b hb
      have onX : total xs (fun z => if r z b then 1 else 0) =
                 total xs (fun z => if a=z then 1 else 0) := by
        apply total_congr
        intro z hz
        by_cases q : r z b
        · simp [unique z hz q,related]
        · have ne : a ≠ z := fun e => q (e ▸ related)
          simp [q,ne]
      rw [onX,total_single _ dx a (fun _ => 1)]
      simp [ha]

end FrustratedParking.Counting

#print axioms FrustratedParking.Counting.layouts_length
#print axioms FrustratedParking.Counting.coords_spec
#print axioms FrustratedParking.Counting.coords_nodup
#print axioms FrustratedParking.Counting.coords_weight
#print axioms FrustratedParking.Counting.coords_length
#print axioms FrustratedParking.Counting.exactCoords_spec
#print axioms FrustratedParking.Counting.exactCoords_nodup
#print axioms FrustratedParking.Counting.exactCoords_zero
#print axioms FrustratedParking.Counting.exactCoords_succ
#print axioms FrustratedParking.Counting.layouts_rect
#print axioms FrustratedParking.Counting.codes_spec
#print axioms FrustratedParking.Counting.codes_nodup
#print axioms FrustratedParking.Counting.codes_length
#print axioms FrustratedParking.Counting.peel_as_coordinates
#print axioms FrustratedParking.Counting.length_transport_of_relation
