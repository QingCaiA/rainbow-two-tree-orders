const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict"),vm=require("node:vm");
const body=fs.readFileSync(path.resolve(__dirname,"..","预算比较.html"),"utf8");
const dom=new Map([...body.matchAll(/ id="([^"]+)"/g)].map(m=>[m[1],{value:0}]));
const box={document:{getElementById:id=>dom.get(id)}};
const code=body.split('<script>')[1].split('</script>')[0];
assert(!/https?:|fetch\(/.test(body));
vm.runInNewContext(code+'\nthis.power=exp',box);
dom.get('eg').onclick();
assert.equal(dom.get('bval').textContent,'1.333');
assert.equal(dom.get('gval').textContent,'1.250');
dom.get('cut').onclick();
assert.equal(dom.get('fval').textContent,'1.100');
dom.get('base').onclick();
assert.equal(dom.get('gval').textContent,'1.333');
assert.equal((dom.get('plot').innerHTML.match(/<circle/g)||[]).length,3);
for(let a=0;a<=120;a++)for(let b=0;b<=120;b++){
 const powers=box.power(a/120,b/120);
 const ints=[Math.min(480,540-1.5*a,720-3*b),Math.min(480-a,720-3*b),Math.min(450,480-a,720-3*b)];
 assert(powers.every((p,i)=>Math.abs(p*360-ints[i])<1e-9));
}
console.log('PASS 14641 power triples, 3 presets, 3 markers. DOM stub, no visual rendering claim.');
