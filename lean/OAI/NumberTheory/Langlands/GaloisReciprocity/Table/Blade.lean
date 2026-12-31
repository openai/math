module
import OAI.NumberTheory.Langlands.ScoreAlgebra

public import OAI.NumberTheory.Langlands.GaloisReciprocity.TableConcert
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.PenLength

/-!
# Rate-competition data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {k : ℕ}

/-- Active static coordinates. -/
def active (l : Set (Fin k)) : Set (Pen k) := {.z,.j,.u} ∪ Pen.w '' l

lemma waves_active (l : Set (Fin k)) : Pen.w '' l ⊆ active l := Set.subset_union_right

lemma pivots_active (l : Set (Fin k)) : ({.z,.j} : Set (Pen k)) ⊆ active l :=
  fun _ h => Or.inl (h.imp_right Or.inl)

lemma active_mono {l s : Set (Fin k)} (h : l ⊆ s) : active l ⊆ active s :=
  Set.union_subset_union_right _ (Set.image_mono h)

variable {t : Terrain}

structure Blade (R : Type) [CommRing R] (k : ℕ) (d : Desk t) where
  C : Chamber R k d.F.Single
  /-- Offset score. -/
  O : Biscore d.F.Single

namespace Blade
variable {R : Type} [CommRing R] {d e j : Desk t}
  (x : Blade R k d) (y : Blade R k e)

/-- Rate conditions; unit variance q, offset variance o. -/
structure Sharp (c : Nat.Primes → ℤ → R) (r : ℝ) (l : Set (Fin k)) (q o : ℝ) : Prop where
  sound : x.C.Sound r q
  play : x.C.Play d c
  flat : FlatKey d x.O
  H : x.C.H.Comm x.O
  F : x.C.F.Comm x.O
  X {A} : A ≤ block (active l) → (x.C.X A).Comm x.O
  bell : Bell x.O.pos o
  add {A} : A ≤ block (active l) →
    Bell (x.O.pos + (x.C.X A).pos) (o + spanLen A * q)
  snap (v) (h : wav v ∈ block (Pen.w '' l)) :
    ∃ B, x.C.Snap B v ∧ B.Sound r q ∧ B.Play d c ∧
      B.F.Comm x.O ∧ (B.axis .u).Comm x.O

@[simps] def push (f : d.Push j) : Blade R k j :=
  ⟨x.C.push f.fone, x.O.push f.fone⟩

variable {f : d.Push j} {g : e.Push j} (F : Desk.Fusion f g)

@[simps] def tensor : Blade R k j :=
  ⟨x.C.tensor y.C F.music, x.O.tensor F.music y.O⟩

variable {x y}
namespace Sharp

variable {c : Nat.Primes → ℤ → R} {r q o : ℝ} {l : Set (Fin k)}
  (a : x.Sharp c r l q o)

include a

lemma mono {s} (h : s ⊆ l) : x.Sharp c r s q o :=
  {a with
    X := fun ha => a.X (ha.trans (block_mono (active_mono h)))
    add := fun ha => a.add (ha.trans (block_mono (active_mono h)))
    snap := fun v hv => a.snap v (block_mono (Set.image_mono h) hv)}

lemma push (f : d.Push j) : (x.push f).Sharp c r l q o where
  sound := a.sound.push _
  play := a.play.push f
  flat := a.flat.push f
  H := a.H.push _
  F := a.F.push _
  X h := (a.X h).push _
  bell := a.bell.map _
  add h := by simpa only [RankHom.mapScore_add] using! (a.add h).map f.fone
  snap v h := by
    obtain ⟨_,s,t,p,u,v⟩ := a.snap v h
    exact ⟨_,s.push f,t.push _,p.push f,u.push _,v.push _⟩

lemma tensor (rich : j.Rich) {q' o'} (b : y.Sharp c r l q' o') :
    (x.tensor y F).Sharp c r l (q+q') (o+o') where
  sound := a.sound.tensor _ b.sound d.F.len_one e.F.len_one
  play := a.play.tensor F rich b.play
  flat := a.flat.tensor F b.flat
  H := a.H.tensor _ b.H
  F := a.F.tensor _ b.F
  X h := (a.X h).tensor _ (b.X h)
  bell := a.bell.tensor _ d.F.len_one e.F.len_one b.bell
  add h := by
    rw [mul_add,add_add_add_comm]
    simpa only [IndepPair.tensor_add] using!
      (a.add h).tensor F.music d.F.len_one e.F.len_one (b.add h)
  snap v h := by
    obtain ⟨_,s,t,p,u,w⟩ := a.snap v h
    obtain ⟨_,s',t',p',u',w'⟩ := b.snap v h
    exact ⟨_,s.tensor F s',t.tensor _ t' d.F.len_one e.F.len_one,
      p.tensor F rich p',u.tensor _ u',w.tensor _ w'⟩

end Sharp

/-- Adjoin passive offset. -/
@[simps] def pay (x : Blade R k d) (P : Biscore e.F.Single) : Blade R k j :=
  ⟨x.C.push f.fone,x.O.tensor F.music P⟩

namespace Sharp

variable {c : Nat.Primes → ℤ → R} {r q o : ℝ} {l : Set (Fin k)}
  (a : x.Sharp c r l q o)

include a

lemma pay {P o'} (p : FlatKey e P) (b : Bell P.pos o') :
    (x.pay F P).Sharp c r l q (o+o') where
  sound := a.sound.push _
  play := a.play.push _
  flat := a.flat.tensor F p
  H := (a.H.symm.tensor_left (T:=F.music)).symm
  F := (a.F.symm.tensor_left (T:=F.music)).symm
  X h := ((a.X h).symm.tensor_left (T:=F.music)).symm
  bell := a.bell.tensor _ d.F.len_one e.F.len_one b
  add {A} h := by
    let X := (x.C.X A).pos
    have E : ((x.pay F P).C.X A).pos = F.music.tensor X 0 := by
      rw [IndepPair.tensor,RankHom.mapScore_zero,add_zero]
      rfl
    rw [E,pay_O,Biscore.tensor_pos, ← IndepPair.tensor_add,add_zero,add_right_comm o]
    exact (a.add h).tensor _ d.F.len_one e.F.len_one b
  snap v h := by
    obtain ⟨_,s,t,p',u,w⟩ := a.snap v h
    exact ⟨_,s.push f,t.push _,p'.push _,
      (u.symm.tensor_left (T:=F.music)).symm,(w.symm.tensor_left (T:=F.music)).symm⟩

end Sharp
end Blade

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
