import typst
import diagrams
for name in ("Guide","Toroidal"):
    typst.compile(name+".typ", output=name+".pdf")
