import AssemblyBase

namespace FrustratedParking.Assembly
open Cut Counting BlockProduct Geometry

theorem groupedGood_drive (shapes : List (List Group)) (v ps : Street)
    (h : groupedGood shapes v ps) : ∃ bs, drive ps v = some (bs,[]) := by
  induction shapes generalizing v ps with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],rfl⟩
  | cons g gs ih =>
    obtain ⟨labels,q,b,w,_,_,rfl,dr,_,tail⟩ := h
    obtain ⟨cs,e⟩ := ih w q tail
    refine ⟨b++cs,?_⟩
    rw [drive_append,dr]
    simp [e]

theorem groupPrefs_len (groups : List Group) (labels : Street)
    (len : labels.length = groups.length) : (groupPrefs groups labels).length = blockLen groups := by
  induction groups generalizing labels with
  | nil => simp [groupPrefs,blockLen]
  | cons g gs ih =>
    cases labels with
    | nil => simp at len
    | cons p ps =>
      simp [groupPrefs,blockLen,ih ps (by simpa using len)]

theorem trace_selected_mem (ps v : Street) (x : Nat) :
    x ∈ selected ps (trace ps v).1 ↔ x ∈ v ∧ x ∈ ps := by
  induction ps generalizing v with
  | nil => simp [selected]
  | cons p ps ih =>
    change x ∈ selected (p::ps) (decide (p ∈ v)::(trace ps (remove p v)).1) ↔ _
    by_cases h : p ∈ v
    · by_cases e : x = p
      · subst x; simp [selected,h]
      · simp [selected,h,e,ih]
    · by_cases e : x = p
      · subst x; simp [selected,h,ih]
      · simp [selected,h,e,ih]

theorem code_lucky_eq (xs : Street) (M : Nat) (a : Code)
    (av : Valid (xs++[M]) M a) (hp : Below M xs) (bs : List Bool)
    (h : (trace (xs++[M]) (low M (reconstruct a).2)).1 = bs) :
    a.luckyPrefs = ((List.range a.c).reverse).filter (fun x => decide (x ∈ selected (xs++[M]) bs)) := by
  apply desc_ext av.2.2.1 (List.Pairwise.filter _ (List.pairwise_reverse.mpr List.pairwise_lt_range))
  intro x
  have pb : Below M (xs++[M]) := by
    intro y hy
    simp only [List.mem_append,List.mem_singleton] at hy
    exact hy.elim (hp y) (fun e => e ▸ Nat.le_refl _)
  have js := reconstructed_lucky_set (xs++[M]) M a av pb
  rw [← h]
  simp only [List.mem_filter,List.mem_reverse,List.mem_range,decide_eq_true_eq,trace_selected_mem]
  -- Rewriting membership in the recovered lucky set uses the equality js.
  have recMem : x ∈ a.luckyPrefs ↔ x ∈ (reconstruct a).2 ∧ x ∈ xs++[M] := by
    rw [← js]; simp
  constructor
  · intro h
    have m := recMem.mp h
    exact ⟨av.2.2.2.2.1 x h, ⟨by simp [low,m.1,pb x m.2],m.2⟩⟩
  · rintro ⟨_,lv,hp'⟩
    exact recMem.mpr ⟨(List.mem_filter.mp lv).1,hp'⟩

def makeCode (c : Nat) (w ps : Street) (bs : List Bool) (units : Street) : Code :=
  ⟨c,w,((List.range c).reverse).filter (fun x => decide (x ∈ selected ps bs)),units⟩

abbrev TupleCode := Street × (Street × Street) × Street

noncomputable def tupleCodes (g : List Group) (gs : List (List Group)) (h : Nat) : List TupleCode :=
  codes g.length (freeCount (groupKinds g)) h (groupedPairs gs)
    (fun H a => occupiedRoad (carCount gs+H) a.1)

theorem tupleCodes_spec (g : List Group) (gs : List (List Group)) (h : Nat)
    (v w q sel : Street) :
    (v,(w,q),sel) ∈ tupleCodes g gs h ↔ v.length = freeCount (groupKinds g) ∧ v.sum≤h ∧
      (w,q) ∈ groupedPairs gs (g.length+(h-v.sum)) ∧
      sel.Sublist (occupiedRoad (carCount gs+(g.length+(h-v.sum))) w) ∧ sel.length=g.length :=
  codes_spec _ _ _ _ _ _ _ _

def Related (g : List Group) (gs : List (List Group)) (h : Nat)
    (a : Street × Street) (b : TupleCode) : Prop :=
  let c := carCount gs + (g.length + (h-b.1.sum))
  let p := groupPrefs g b.2.2.reverse
  a.2 = p ++ b.2.1.2 ∧
    ∃ bs units, gDecode (groupKinds g) b.1 = some (bs,units) ∧
      reconstruct (makeCode c b.2.1.1 p bs units) = (carCount (g::gs)+h,a.1)

theorem tuple_restore (g : List Group) (gne : g ≠ []) (gs : List (List Group)) (h : Nat)
    (z w q sel units : Street)
    (B : List Bool) (hb : (z,(w,q),sel) ∈ tupleCodes g gs h)
    (dec : gDecode (groupKinds g) z = some (B,units)) :
    let H := g.length+(h-z.sum)
    let c := carCount gs+H
    let p := groupPrefs g sel.reverse
    let a := makeCode c w p B units
    (reconstruct a).1 = carCount (g::gs)+h ∧
      ((reconstruct a).2,p++q) ∈ groupedPairs (g::gs) h ∧
      ∃ xs M, p = xs++[M] ∧ Below M xs ∧ Valid p M a ∧
        drive p (reconstruct a).2 = some (B,w) ∧
        extract p M (reconstruct a).1 (reconstruct a).2 = a := by
  let H := g.length+(h-z.sum)
  let c := carCount gs+H
  let p := groupPrefs g sel.reverse
  let a := makeCode c w p B units
  obtain ⟨zlen,zsum,tail,sub,sl⟩ := (tupleCodes_spec g gs h z w q sel).mp hb
  obtain ⟨wc,wl,ql,qb,tgood⟩ := (groupedPairs_spec gs H w q).mp tail
  obtain ⟨wd,wb⟩ := (sublist_road_iff c w).mp wc
  obtain ⟨sd,sb⟩ := (occupied_sublist_iff c sel w).mp sub
  have asc : sel.reverse.Pairwise (· < ·) := List.pairwise_reverse.mpr sd
  have ll : sel.reverse.length = g.length := by simpa using sl
  obtain ⟨xs,M,pe,px,ml,mb⟩ := groupPrefs_terminal g sel.reverse gne asc ll
  have ml' : M ∈ sel := by simpa using ml
  have mc := (sb M ml').1
  have nd : sel.reverse.Nodup := asc.imp Nat.ne_of_lt
  have legal := group_legal g sel.reverse B nd ll (compatible_decoded _ _ _ (g_decode_sum _ _ _ _ dec).1)
  rw [pe] at legal
  have no : ∀ x ∈ w, x ∉ xs++[M] := by
    intro x hw hx
    rw [← pe] at hx
    have xs := groupPrefs_subset _ _ hx
    have sx : x ∈ sel := by simpa using xs
    exact (sb x sx).2 hw
  obtain ⟨av,dr,ex⟩ := free_coords_restore xs M c w px mc wd wb no _ z B units dec legal
  have pa : p = xs++[M] := pe
  have va : Valid p M a := by simpa [a,makeCode,pa] using av
  have run : drive p (reconstruct a).2 = some (B,w) := by simpa [a,makeCode,pa] using dr
  have enc : extract p M (reconstruct a).1 (reconstruct a).2 = a := by simpa [a,makeCode,pa] using ex
  have vd := reconstruct_desc p M a va
  have vb := reconstruct_bound p M a va
  have vl := drive_length vd run
  have pl := groupPrefs_len g sel.reverse ll
  have vl' : (reconstruct a).2.length = carCount (g::gs) := by dsimp [carCount]; rw [vl]; dsimp [p]; omega
  obtain ⟨_,ndj,ct⟩ := selected_properties _ _ legal
  have jm : ∀ x, x ∈ a.luckyPrefs ↔ x ∈ selected (xs++[M]) B := by
    intro x
    simp [a,makeCode,pa]
    intro hx
    have hh := selected_subset _ _ hx
    simp only [List.mem_append,List.mem_singleton] at hh
    rcases hh with e|rfl
    · exact Nat.lt_of_le_of_lt (px x e) mc
    · exact mc
  have jp := (List.perm_ext_iff_of_nodup (va.2.2.1.imp Nat.ne_of_gt) ndj).mpr jm
  have lc : B.count true = a.luckyPrefs.length := by rw [jp.length_eq,ct]
  have occ := g_occupancy _ M a va _ B z dec lc
  rw [groupKinds_leaders] at occ
  have vlBound : (reconstruct a).2.length ≤ (reconstruct a).1 := by
    have hs := (sublist_road_iff _ _).mpr ⟨vd,vb⟩
    simpa [road] using hs.length_le
  have size : (reconstruct a).1 = carCount (g::gs)+h := by
    have ac : a.c = c := rfl
    have aw : a.tail = w := rfl
    rw [ac,aw,wl] at occ
    dsimp only [c,H] at occ
    omega
  refine ⟨size,?_,xs,M,pa,px,va,run,enc⟩
  apply (groupedPairs_spec _ _ _ _).mpr
  refine ⟨?_,vl',?_,?_,⟨sel.reverse,q,B,w,asc,ll,rfl,run,compatible_decoded _ _ _ (g_decode_sum _ _ _ _ dec).1,tgood⟩⟩
  · rw [← size]; exact (sublist_road_iff _ _).mpr ⟨vd,vb⟩
  · simp [carCount,ql,pl]
  · intro x hx
    rw [← size]
    have cb : c ≤ (reconstruct a).1 := by simp [a,makeCode,reconstruct]
    rcases List.mem_append.mp hx with hx|hx
    · have sx := groupPrefs_subset _ _ hx
      have sx' : x ∈ sel := by simpa using sx
      exact Nat.lt_of_lt_of_le (sb x sx').1 cb
    · exact Nat.lt_of_lt_of_le (qb x hx) cb

theorem related_exists_fromX (g : List Group) (gne : g ≠ []) (gs : List (List Group)) (h : Nat)
    (v word : Street) (ha : (v,word) ∈ groupedPairs (g::gs) h) :
    ∃ b ∈ tupleCodes g gs h, Related g gs h (v,word) b := by
  let N := carCount (g::gs)+h
  obtain ⟨sub,vlen,wlen,wb,good⟩ := (groupedPairs_spec (g::gs) h v word).mp ha
  obtain ⟨vd,vb⟩ := (sublist_road_iff N v).mp sub
  obtain ⟨labels,q,bs,w,asc,ll,wordEq,run,comp,tgood⟩ := good
  let p := groupPrefs g labels
  obtain ⟨xs,M,pe,px,ml,mb⟩ := groupPrefs_terminal g labels gne asc ll
  have mn : M < N := wb M (by rw [wordEq]; exact List.mem_append_left _ (labels_in_groupPrefs g labels ll ml))
  have success : ∃ w, (drive (xs++[M]) v).map Prod.snd = some w := by
    refine ⟨w,?_⟩
    rw [← pe,run]; rfl
  obtain ⟨av,restore⟩ := extract_valid_and_restore xs M N v px mn vd vb success
  let a := extract p M N v
  have peq : p = xs++[M] := pe
  have av' : Valid p M a := by dsimp only [a]; rw [peq]; exact av
  have ra : reconstruct a = (N,v) := by dsimp only [a]; rw [peq]; exact restore
  have avx : Valid (xs++[M]) M a := by rw [← peq]; exact av'
  have dw := reconstructed_drives xs M a avx px
  rw [← pe,ra,run] at dw
  have aw : a.tail = w := by simpa using dw.symm
  have tr : (trace p (low M (reconstruct a).2)).1 = bs := by
    rw [ra]
    have eq := direct_block_canonical xs v M vd px
    rw [← pe,run] at eq
    dsimp only at eq
    change some (bs,w) =
      if (trace p (low M v)).1.count false ≤ (high M v).length then
        some ((trace p (low M v)).1, (high M v).drop ((trace p (low M v)).1.count false) ++ (trace p (low M v)).2)
      else none at eq
    split at eq <;> simp_all
  have acmp : compatible (groupKinds g) (trace (xs++[M]) (low M (reconstruct a).2)).1 := by
    rw [← pe,tr]; exact comp
  obtain ⟨z,zdec,zlen,zocc,zuniq⟩ := physical_g_coordinates xs M a avx px _ acmp
  rw [← pe,tr] at zdec
  rw [groupKinds_leaders,ra] at zocc
  have srcH : N - v.length = h := by dsimp [N]; omega
  change N-v.length+g.length = a.c-a.tail.length+z.sum at zocc
  rw [srcH,aw] at zocc
  have dlen := drive_length vd run
  have plen := groupPrefs_len g labels ll
  have wtlen : w.length = carCount gs := by dsimp [carCount] at vlen; omega
  have qtlen : q.length = carCount gs := by rw [wordEq,List.length_append,plen] at wlen; dsimp [carCount] at wlen; omega
  have wd : Desc w := by rw [← aw]; exact av'.2.1
  have bb : Bound a.c w := by rw [← aw]; exact av'.2.2.2.1
  have wo := (sublist_road_iff a.c w).mpr ⟨wd,bb⟩
  have woLen := occupiedRoad_length wo
  have cGe : w.length ≤ a.c := by simpa [road] using wo.length_le
  have selIn : labels.reverse.Sublist (occupiedRoad a.c w) := by
    apply (occupied_sublist_iff a.c labels.reverse w).mpr
    refine ⟨List.pairwise_reverse.mpr asc,?_⟩
    intro x hx
    have hl : x ∈ labels := by simpa using hx
    have ht := group_selection_at_cut xs M a avx px g labels ll pe x hl
    simpa [aw] using ht
  have kLe := selIn.length_le
  rw [List.length_reverse,ll] at kLe
  have zLe : z.sum ≤ h := by omega
  have ce : a.c = carCount gs+(g.length+(h-z.sum)) := by omega
  have qBound := later_preferences_in_prefix bb (by obtain ⟨b,e⟩ := groupedGood_drive gs w q tgood; exact ⟨b,[],e⟩)
  have tmem : (w,q) ∈ groupedPairs gs (g.length+(h-z.sum)) := by
    apply (groupedPairs_spec gs _ w q).mpr
    exact ⟨ce ▸ wo,wtlen,qtlen,ce ▸ qBound,tgood⟩
  have tmem' : (z,(w,q),labels.reverse) ∈ tupleCodes g gs h := (tupleCodes_spec g gs h z w q labels.reverse).mpr
    ⟨zlen,zLe,tmem,ce ▸ selIn,by simpa using ll⟩
  refine ⟨(z,(w,q),labels.reverse),tmem',?_⟩
  have ae : a = makeCode (carCount gs+(g.length+(h-z.sum))) w p bs a.units := by
    have tr' : (trace (xs++[M]) (low M (reconstruct a).2)).1 = bs := by rw [← peq]; exact tr
    have jl := code_lucky_eq xs M a avx px bs tr'
    rw [← peq] at jl
    rw [← ce, ← aw]
    unfold makeCode
    rw [← jl]
  change word = groupPrefs g labels.reverse.reverse ++ q ∧
      ∃ B U, gDecode (groupKinds g) z = some (B,U) ∧
        reconstruct (makeCode (carCount gs+(g.length+(h-z.sum))) w (groupPrefs g labels.reverse.reverse) B U) = (N,v)
  refine ⟨by simpa using wordEq,bs,a.units,zdec,?_⟩
  rw [List.reverse_reverse]
  change reconstruct (makeCode (carCount gs+(g.length+(h-z.sum))) w p bs a.units) = (N,v)
  rw [← ae,ra]

theorem related_exists_fromY (g : List Group) (gne : g ≠ []) (gs : List (List Group)) (h : Nat)
    (b : TupleCode) (hb : b ∈ tupleCodes g gs h) :
    ∃ a ∈ groupedPairs (g::gs) h, Related g gs h a b := by
  obtain ⟨z,⟨w,q⟩,sel⟩ := b
  have zlen := ((tupleCodes_spec g gs h z w q sel).mp hb).1
  obtain ⟨⟨B,U⟩,dec⟩ := (g_decode_length (groupKinds g) z).mpr zlen
  let c := carCount gs+(g.length+(h-z.sum))
  let p := groupPrefs g sel.reverse
  let a := makeCode c w p B U
  obtain ⟨size,mem,_,_⟩ := tuple_restore g gne gs h z w q sel U B hb dec
  refine ⟨((reconstruct a).2,p++q),mem, rfl,B,U,dec,?_⟩
  exact Prod.ext size rfl

theorem related_unique_fromY (g : List Group) (gs : List (List Group)) (h : Nat)
    (a a' : Street × Street) (b : TupleCode)
    (ha : Related g gs h a b) (ha' : Related g gs h a' b) : a'=a := by
  obtain ⟨z,⟨w,q⟩,sel⟩ := b
  obtain ⟨eq,B,U,d,e⟩ := ha
  obtain ⟨eq',B',U',d',e'⟩ := ha'
  have hd : (B,U)=(B',U') := by rw [d] at d'; exact Option.some.inj d'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
  have h := e.symm.trans e'
  exact Prod.ext (Prod.mk.inj h).2.symm (eq'.trans eq.symm)

theorem related_unique_fromX (g : List Group) (gne : g ≠ []) (gs : List (List Group)) (h : Nat)
    (a : Street × Street) (b b' : TupleCode)
    (hb : b ∈ tupleCodes g gs h) (hb' : b' ∈ tupleCodes g gs h)
    (r : Related g gs h a b) (r' : Related g gs h a b') : b'=b := by
  obtain ⟨z,⟨w,q⟩,sel⟩ := b
  obtain ⟨z',⟨w',q'⟩,sel'⟩ := b'
  obtain ⟨eq,B,U,dec,recEq⟩ := r
  obtain ⟨eq',B',U',dec',recEq'⟩ := r'
  let p := groupPrefs g sel.reverse
  let p' := groupPrefs g sel'.reverse
  let c := carCount gs+(g.length+(h-z.sum))
  let c' := carCount gs+(g.length+(h-z'.sum))
  let x := makeCode c w p B U
  let x' := makeCode c' w' p' B' U'
  have l := (((tupleCodes_spec g gs h z w q sel).mp hb).2.2.2.2)
  have l' := (((tupleCodes_spec g gs h z' w' q' sel').mp hb').2.2.2.2)
  have ll : sel.reverse.length = g.length := by simpa using l
  have ll' : sel'.reverse.length = g.length := by simpa using l'
  have pl : p.length = blockLen g := groupPrefs_len g sel.reverse ll
  have pl' : p'.length = blockLen g := groupPrefs_len g sel'.reverse ll'
  have we : p++q = p'++q' := eq.symm.trans eq'
  have heads : p = p' := List.append_inj_left we (pl.trans pl'.symm)
  have tails : q=q' := List.append_inj_right we (pl.trans pl'.symm)
  have choice : sel = sel' := by
    have he := groupPrefs_inj g sel.reverse sel'.reverse ll ll' heads
    simpa using congrArg List.reverse he
  obtain ⟨sz,mem,xs,M,pe,px,va,dr,ex⟩ := tuple_restore g gne gs h z w q sel U B hb dec
  obtain ⟨sz',mem',ys,M',pe',py,va',dr',ex'⟩ := tuple_restore g gne gs h z' w' q' sel' U' B' hb' dec'
  have hs : xs++[M] = ys++[M'] := pe.symm.trans (heads.trans pe')
  obtain ⟨hx,hm⟩ := List.append_singleton_inj.mp hs
  have rd : reconstruct x = reconstruct x' := recEq.trans recEq'.symm
  have xe : x=x' := by
    change extract p M (reconstruct x).1 (reconstruct x).2 = x at ex
    change extract p' M' (reconstruct x').1 (reconstruct x').2 = x' at ex'
    rw [heads,hm,rd] at ex
    exact ex.symm.trans ex'
  have weq : w=w' := congrArg Code.tail xe
  have ue : U=U' := congrArg Code.units xe
  have de : B=B' := by
    change drive p (reconstruct x).2 = some (B,w) at dr
    rw [heads,rd] at dr
    have e := dr.symm.trans dr'
    exact (Prod.mk.inj (Option.some.inj e)).1
  have ze : z=z' := by
    have e := (free_coordinates _ _ _ _).mp dec
    have e' := (free_coordinates _ _ _ _).mp dec'
    rw [de,ue,e'] at e
    exact (Option.some.inj e).symm
  simp [ze,weq,tails,choice]

theorem grouped_cut_count (g : List Group) (hne : g ≠ []) (gs : List (List Group)) (h : Nat) :
    (groupedPairs (g::gs) h).length =
     allocate (freeCount (groupKinds g)) (fun j => rect g.length j * (groupedPairs gs (g.length+j)).length) h := by
  classical
  have count := length_transport_of_relation (groupedPairs (g::gs) h) (tupleCodes g gs h)
    (groupedPairs_nodup _ _)
    (codes_nodup _ _ _ _ _ (groupedPairs_nodup gs) (fun _ _ _ => occupiedRoad_nodup _ _)) (Related g gs h)
    (fun a ha => by
      obtain ⟨v,ps⟩ := a
      obtain ⟨b,hb,he⟩ := related_exists_fromX g hne gs h v ps ha
      exact ⟨b,hb,he,fun z hz hr => related_unique_fromX g hne gs h _ b z hb hz he hr⟩)
    (fun b hb => by
      obtain ⟨a,ha,he⟩ := related_exists_fromY g hne gs h b hb
      exact ⟨a,ha,he,fun y hy hr => related_unique_fromY g gs h a y b he hr⟩)
  rw [count,tupleCodes,codes_length _ _ _ _ _ (grouped_occupancy gs)]

theorem grouped_empty_count (h : Nat) : (groupedPairs [] h).length = 1 := by
  have hp : (groupedPairs [] h).Perm [([],[])] := (List.perm_ext_iff_of_nodup
    (groupedPairs_nodup [] h) (by simp)).mpr (by
      intro a
      obtain ⟨v,ps⟩ := a
      rw [groupedPairs_spec]
      cases v <;> cases ps <;> simp [carCount,groupedGood])
  simpa using hp.length_eq

/-- End-to-end counting of literal successful parking pairs with specified
monotone group shapes and required lucky leaders, derived by induction from
the actual cut/restore bijection, not a recurrence postulate. -/
theorem grouped_peel (shapes : List (List Group)) (h : Nat)
    (nonempty : ∀ g ∈ shapes, g ≠ []) :
    (groupedPairs shapes h).length = peel (specBlocks shapes) h := by
  induction shapes generalizing h with
  | nil => simpa [specBlocks,peel] using grouped_empty_count h
  | cons g gs ih =>
    have ge := nonempty g (by simp)
    have gn : ∀ p ∈ gs, p ≠ [] := fun p hp => nonempty p (by simp [hp])
    rw [grouped_cut_count g ge gs h]
    have e : (fun j => rect g.length j * (groupedPairs gs (g.length+j)).length) =
        (fun j => rect g.length j * peel (specBlocks gs) (g.length+j)) := by
      funext j; rw [ih _ gn]
    rw [e]
    rfl

/-- The full compact binomial product for arbitrary group multiplicities,
arbitrary required-lucky leaders, arbitrary h, and any number of blocks.
Both sides use explicit definitions and no external assumptions. -/
theorem grouped_binomial_product (shapes : List (List Group)) (h : Nat)
    (nonempty : ∀ g ∈ shapes, g ≠ []) :
    (groupedPairs shapes h).length =
      binom (dim (specBlocks shapes)+h) h * binomialFactors (specBlocks shapes) := by
  rw [grouped_peel shapes h nonempty,peel_binomial_product]

def requiredCount (groups : List Group) : Nat := groups.countP (·.required)

def totalRequired (shapes : List (List Group)) : Nat :=
  (shapes.map requiredCount).sum

def totalLeaders (shapes : List (List Group)) : Nat := (shapes.map List.length).sum

theorem free_count_parameter (g : List Group) :
    freeCount (groupKinds g)+requiredCount g = blockLen g := by
  rw [groupKinds_free]
  induction g with
  | nil => rfl
  | cons a g ih =>
    by_cases h : a.required = true <;> simp [requiredCount,blockLen,h] at ih ⊢ <;> omega

/-- Written paper exponent n+K-|S| is exactly the formal D parameter.
The addition-only form avoids natural-number underflow. -/
theorem dimension_parameter (shapes : List (List Group)) :
    dim (specBlocks shapes)+totalRequired shapes = carCount shapes+totalLeaders shapes := by
  induction shapes with
  | nil => rfl
  | cons g gs ih =>
    have h := free_count_parameter g
    simp [specBlocks,dim,totalRequired,carCount,totalLeaders] at ih ⊢
    omega

end FrustratedParking.Assembly

#print axioms FrustratedParking.Assembly.grouped_cut_count
#print axioms FrustratedParking.Assembly.grouped_peel
#print axioms FrustratedParking.Assembly.grouped_binomial_product

