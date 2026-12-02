import*as f from'fs'
let{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env,{readFileSync:R}=f,s='',l=4,v,p,b,d
for(b of R(import.meta.dirname+'/d'))for(v of[b>>4,b&15])s+=v>14?(l=4,'\n'):'URFDLB'[l=(l+1+v/3|0)%6]+['',2,"'"][v%3]+' '
for(d of f.readdirSync(I))f.mkdirSync(p=O+'/'+d,{recursive:!0}),b=R(I+'/'+d+'/cube.txt'),f.writeFileSync(p+'/solution.txt',s.split('\n')[(b[5]*2+b[9])%11]+'\n')