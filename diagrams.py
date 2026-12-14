"""Draw exact coordinate and graph diagrams for the guide."""
from math import pi,sin,cos
from pathlib import Path
ink='#16344a'
green='#007362'
red='#aa4824'
def dot(x,y,r,c):return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>'
def line(a,b,c,w=2):return f'<line x1="{a[0]}" y1="{a[1]}" x2="{b[0]}" y2="{b[1]}" stroke="{c}" stroke-width="{w}"/>'
def label(x,y,s,c=ink,r=15):return f'<text x="{x}" y="{y}" font-weight="bold" text-anchor="middle" font-family="DejaVu Sans" font-size="{r}" fill="{c}">{s}</text>'
def save(name,H,s):Path('docs/'+name+'.svg').write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="540" height="{H}" viewBox="0 0 540 {H}">'+s+'</svg>')
s=''
for cx,target in [(90,6),(270,5),(450,4)]:
 def xy(i,r=58):return (cx+r*sin(pi*i/4),86-r*cos(pi*i/4))
 for i in range(8):s+=line(xy(i),xy(i+1),green if i>=target else '#bfccd4',5 if i>=target else 2)
 for i in range(8):
  x,y=xy(i);s+=dot(x,y,12,green if i in (0,target) else ink)+label(x,y+5,i,'white',13)
 s+=label(cx,91,str(8-target)+' steps',green,14)
save('rings',170,s)
s=''
for cx,paint in [(135,False),(405,True)]:
 points=[(cx-80,31),(cx+80,31),(cx+80,135),(cx-80,135)]
 for i,j in [(0,1),(1,2),(2,3),(3,0)]:s+=line(points[i],points[j],ink,2.6)
 for i,(x,y) in enumerate(points):
  s+=dot(x,y,16,([red,green][i%2] if paint else ink))+label(x,y+5,'ABCD'[i],'white')
 s+=label(cx,88,'4 points' if not paint else '2 colors',ink,14)
save('colors',165,s)
