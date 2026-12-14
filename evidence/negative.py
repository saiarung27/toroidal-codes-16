import struct,subprocess,pathlib,tempfile
with tempfile.TemporaryDirectory() as directory:
 tmp=pathlib.Path(directory)/'broken'
 a=pathlib.Path('7-4-13.proof').read_bytes()
 b,z,m=struct.unpack_from('<HHH',a)
 head=6+2*m
 for label,bad in [('absent case',b''),('duplicate candidate',a[:6]+a[8:10]+a[8:head]),('unjustified leaf',a[:head]+bytes(2)),('invalid branch',a[:head]+bytes([255,255]))]:
  tmp.write_bytes(bad)
  proc=subprocess.run(['./verify','7','4','13',str(tmp)],capture_output=True)
  assert proc.returncode==1 and b'REJECT' in proc.stderr
  print(label,proc.stderr.decode().strip())
