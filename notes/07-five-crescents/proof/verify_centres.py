import subprocess,os,sys,concurrent.futures
from pathlib import Path
lean=os.environ.get('LEAN','lean')
os.environ['LEAN_PATH']='.'
def run(i):
 b=Path('tests')/('At'+str(i))
 with open(b.with_suffix('.log'),'w') as log:
  cp=subprocess.run([lean,'-j','1','-o',b.with_suffix('.olean'),b.with_suffix('.lean')],stdout=log,stderr=subprocess.STDOUT)
 if cp.returncode: raise RuntimeError((str(b),b.with_suffix('.log').read_text()[:1000]))
 return i
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','2'))) as e:
 for i in e.map(run,range(52)):print('kernel checked centre',i,flush=True)
