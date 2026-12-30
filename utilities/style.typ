#set document(title: "平面单位距离的一个显式上界", author: "研究稿")
#let ink = rgb("#172f42")
#let accent = rgb("#0b675e")
#let sans = ("Liberation Sans","Noto Sans CJK SC")
#set text(font: ("Libertinus Serif","Noto Serif CJK SC"), lang: "zh", size: 10.25pt,fill:rgb("#141e27"))
#set par(justify: true,leading: .68em, spacing: .89em)
#set page(paper:"a4",
  margin: (left:20mm,right:20mm,top:21mm,bottom:19mm),
  header: context {
    set text(font:sans,size:8.5pt, fill:accent)
    [离散几何 #h(.5em) / #h(.5em) 平面单位距离 #h(1fr) 研究稿 #h(.5em) · #h(.5em) 2026.12]
    v(3pt)
    line(length:100%, stroke: .4pt + rgb("#a7c6c4"))
  },
  footer: context {
    set text(font:sans,size:8.4pt,fill:ink)
    [#h(1fr) #counter(page).display("1") #h(.3em) / #h(.3em) #counter(page).final().at(0)]
  })
#show heading: set text(font:sans,fill:ink)
#show heading.where(level:1): set text(size:21pt,weight: "bold")
#show heading.where(level:2): set text(size:14pt,fill:accent,weight: "bold")
#show heading.where(level:3): set text(size:11.4pt,weight: "bold")
#show heading.where(level:2): set block(above:1.65em,below:.85em)
#show heading.where(level:3): set block(above:1.1em,below:.75em)
#show strong: set text(fill:ink)
#show raw.where(block:true): it=>block(width:100%,inset:8pt,radius:3pt,fill:rgb("#f2f6f6"),it)
#show raw: set text(font:"DejaVu Sans Mono",size:8.5pt)
#show math.equation: set text(font: ("New Computer Modern Math","Noto Serif CJK SC"))
#let eqn(body,tag,i)=block(width:100%,breakable:false,above: .79em,below:.79em)[
  #layout(size=>{
    let w=measure(body).width
    let bound= size.width - if tag!="" {54pt} else {2pt}
    let sc=calc.min(1.0,bound/w)
    metadata((i,sc))
    if tag!="" {place(right+horizon, text(font:"Libertinus Serif",size:9.4pt,fill:ink)[(#tag)])}
    align(center, if sc < 1.0 {scale(x:sc*100%,y:sc*100%,reflow:true,body)} else {body})
  })
]
