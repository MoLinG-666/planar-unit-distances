from pathlib import Path
import subprocess as sp,json,concurrent.futures
ld=Path('/run/udlean/src')
def download(x):
    p=ld/x['name']
    p.mkdir(exist_ok=True,parents=True)
    repo=x['url'].removesuffix('.git').removeprefix('https://github.com/')
    url='https://codeload.github.com/'+repo+'/tar.gz/'+x['rev']
    if not (p/'lean-toolchain').exists():
        sp.run(['bash','-o','pipefail','-c',f'curl -sSLf --retry 2 "{url}" | tar -xz -C "{p}" --strip-components=1'],check=True)
    print(x['name'], x['rev'],flush=True)
pkg=json.loads(Path('references/RichUnitCircles-Lean/lake-manifest.json').read_text())['packages']
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex: list(ex.map(download,pkg))
