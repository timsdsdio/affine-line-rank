// Compare the embedded formulas with Python for every selectable board.
// The smoke test uses a minimal DOM stub. It does not test browser layout.
const fs=require('node:fs'),cp=require('node:child_process'),vm=require('node:vm');
const assert=require('node:assert/strict');
const source=fs.readFileSync(__dirname+'/Smith-explorer.html','utf8').split('<script>')[1].split('</script>')[0];
const els={};
class Elem{
  constructor(){this.style={setProperty(){}};this.classList={toggle(){}};this.children=[]}
  set innerHTML(html){
    this.html=html;
    this.children=Array.from(html.matchAll(/data-i="(\d+)"/g),m=>Object.assign(new Elem(),{dataset:{i:m[1]}}));
    const slider=html.match(/type="range"[^>]+value="(\d+)"/);
    if(slider)document.getElementById('direction').value=slider[1];
  }
  querySelectorAll(){return Array.from(this.html.matchAll(/class="piece"/g),()=>new Elem())}
  setAttribute(){}
  getBoundingClientRect(){return {top:0,bottom:40}}
}
const document={getElementById(id){return els[id] ||= new Elem()}};
const py=cp.execFileSync('python3',['-c','import json,smith_profile as s;print(json.dumps([[str(m) for m in b.multiplicities+b.lengths] for p in [2,3,5,7,11,13,17,19] for b in [s.profile(p,k) for k in range(1,25)]]))'],{cwd:__dirname,encoding:'utf8'});
const js=vm.runInNewContext(source+`
if(!els.result.html.includes('63,618') || !els.method.html.includes('2,673'))throw Error('Wrong starting layer');
let count=0;
for(const p of primes)for(const k of [1,2,3,4,6,12,24]){
  els.prime.value=p;els.depth.value=k;load();
  for(let i=0;i<2*k;i++){
    select(i);
    if(!els.result.html.includes(fmt(b.m[i])))throw Error('invalid result');
    count++;
  }
}
console.log('Layer selection checks:',count);
JSON.stringify(primes.flatMap(p=>compute(p,24).slice(1).map(x=>x.m.concat(x.lengths).map(String))));
`,{document,els,console});
assert.equal(js,JSON.stringify(JSON.parse(py)));
console.log('Matched all '+JSON.parse(js).length+' selectable boards.');
