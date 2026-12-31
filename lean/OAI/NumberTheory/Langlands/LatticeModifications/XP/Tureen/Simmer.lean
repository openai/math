module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.DishAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Table
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Equal live claims of narrow and rich stations

Though leased on potentially different width sets, send entitlements
to vault with equal image when live on narrow. Use eye-year receipt
over the narrow station: `File.eq` reduces the entire price to
order-equivalence on genuine marker branches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen

open Supply PIT Emission

open Oriel EyeYear
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I}
  {F G : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t u : Narrow x} {σ : Type}
  [Serre.Available.{0}]
  (v : Monocle t U F a m) (w : Monocle u U G a m)

local notation "B" => t.bill U F a m
local notation "C" => u.bill U G a m

abbrev Warm (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) :=
  Valuable (M := x.machine m) (m.station U F) (head F a)

variable {p q : Sheet (x.machine m).N ℚ} (reg : Register x U F m)
  (echo : DishEcho t u U F a m)
include reg echo

lemma same_room (l : Warm U F a m p) (r : Warm U G a m p) :
    (v.ι l).range = (w.ι r).range := by
  refine (v.room l).trans (Eq.trans ?_ (w.room r).symm)
  obtain ⟨_,h⟩ := l.swarm.floats
  have file := reg.file h (reg.forms l.swarm)
  exact file.eq reg.full (P := (t.duo F a m).hi p.tag.yaw)
    (Q := (u.duo F a m).hi p.tag.yaw)
    ⟨fun _ hz => (echo _ _ l.live).1 _ _ (file.branch hz).ordinary,
     fun _ hz => (echo _ _ l.live).2 _ _ (file.branch hz).ordinary⟩

def both (l : Warm U F a m p) (r : Warm U G a m p) :
    IsoA (w.see ((C).reader.obj p)) (v.see ((B).reader.obj p)) :=
  (w.monic r).iso (v.monic l) (same_room v w reg echo l r).symm

omit reg echo [Serre.Available] in
private lemma square {A : Ac} [Abel A] {R R' S S' X X' : A}
    {i : Mor R X} {i' : Mor R' X'} {j : Mor S X} {j' : Mor S' X'}
    {mi : i.Monic} {mi' : i'.Monic} {mj : j.Monic} {mj' : j'.Monic}
    {eq : j.range = i.range} {eq' : j'.range = i'.range}
    {f : Mor X X'} {g : Mor R R'} {h : Mor S S'}
    (push : f.push i.range ≤ i'.range)
    (left : g ≫ₐ i' = i ≫ₐ f)
    (right : f.push j.range ≤ j'.range → h ≫ₐ j' = j ≫ₐ f) :
    h ≫ₐ (mj'.iso mi' eq').hom = (mj.iso mi eq).hom ≫ₐ g := by
  apply mi'.cancel.mp
  rw [Mor.seq_assoc,mj'.iso_hom,right (by rwa [eq, eq']),Mor.seq_assoc,left,
    ← Mor.seq_assoc,mj.iso_hom]

lemma both_square
    (l : Warm U F a m p) (r : Warm U G a m p)
    (l' : Warm U F a m q) (r' : Warm U G a m q)
    {e d : MX (x.machine m) p.box q.box}
    (ok : ((t.office F a m).lease (m.station U F)).pass false p q e)
    (eq : d = e) :
    w.see.map ((C).reader.map p q d) ≫ₐ (both v w reg echo l' r').hom =
      (both v w reg echo l r).hom ≫ₐ v.see.map ((B).reader.map p q e) := by
  subst d
  exact square (v.lease l l' e ok) (v.lease_natural l l' e ok) (w.natural r r' e)

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen
