const rx=/^(([^:/\?\.]+):)?(\/\/)?([^:/\?#@]+)(:([0-9]+))?$/;
for (const v of ["localhost:8080","http://localhost:8080","example.com:8080","http://example.com:8080","*.example.org:8080"]){const m=v.match(rx);console.log(v+" -> "+(m?`scheme=${m[2]} host=${m[4]} port=${m[6]}`:"NO FULL MATCH"));}
