import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

abbrev Cell37 := ℤ × ℤ
abbrev Shape37 := Finset Cell37

def near37 (p : Cell37) : Shape37 :=
  {(p.1+1,p.2), (p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)}

def step37 (S : Shape37) : Finset Shape37 :=
  ((S.biUnion near37).filter (fun y => y ∉ S)).image (fun y => insert y S)

def move37 (d p : Cell37) : Cell37 := (p.1 + d.1, p.2 + d.2)

def translate37 (d : Cell37) (s : Shape37) := s.image (move37 d)

def low37 (f : Cell37 → ℤ) (s : Shape37) : ℤ :=
  if h : s.Nonempty then (s.image f).min' (h.image f) else 0

def offset37 (s : Shape37) : Cell37 := (-low37 Prod.fst s, -low37 Prod.snd s)

def norm37 (s : Shape37) := translate37 (offset37 s) s

def fixed37 : ℕ → Finset Shape37
  | 0 => {{(0,0)}}
  | k+1 => (fixed37 k).biUnion (fun s => (step37 s).image norm37)

def turn37 (p : Cell37) : Cell37 := (-p.2,p.1)
def reflect37 (p : Cell37) : Cell37 := (-p.1,p.2)
def R37 (s : Shape37) := s.image turn37
def F37 (s : Shape37) := s.image reflect37

def spins37 (s : Shape37) : Finset Shape37 :=
  {norm37 s,norm37 (R37 s),norm37 (R37 (R37 s)),norm37 (R37 (R37 (R37 s)))}

def full37 (s : Shape37) : Finset Shape37 := spins37 s ∪ spins37 (F37 s)

def tree37 (s : Shape37) : Prop :=
  (∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p.2 < q.2 → (p.1,p.2+1) ∈ s) ∧
  (∀ p ∈ s, ∀ q ∈ s, p.2 = q.2 → p.1 < q.1 → (p.1+1,p.2) ∈ s) ∧
  (∀ p ∈ s, (p.1+1,p.2) ∈ s → (p.1,p.2+1) ∈ s → (p.1+1,p.2+1) ∉ s)

open scoped Classical

noncomputable def trees37 (k : ℕ) : ℕ :=
  (((fixed37 k).filter tree37).image full37).card

def penalty37 (k : ℕ) : ℕ :=
  let q := k / 4
  match k % 4 with
  | 0 => 4*q^3 + q^2 + 4*q + 1
  | 1 => 4*q^3 + 4*q^2 + 5*q + 2
  | 2 => 4*q^3 + 7*q^2 + 8*q + 4
  | _ => 4*q^3 + 10*q^2 + 12*q + 6

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, trees37 k + penalty37 k = 2^k + 2^(k/2)