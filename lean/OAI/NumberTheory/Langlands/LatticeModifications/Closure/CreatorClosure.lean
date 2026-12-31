module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Parcel
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.PointSilk
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Thin
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.GlossaryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PerfectShootClosure

/-!
# Marker insert at a framed plaque

Fidelity wrapper for the center charge prescription,
lines 232–249.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Topology.Langlands
open AG Space _root_.CategoryTheory Wall MGL
open scoped AG.Concrete LatticeModifications.Concrete

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {c : (g.shape g.base).Center}

private lemma total (c : (g.shape g.base).Center) :
    S.clock.totalDim = c.profile.totalDim := by
  have e := g.dim g.base
  rw [Fintype.card_unit, mul_one, Shape.dim, Fintype.sum_unique] at e
  exact e.symm

private lemma degree (z : c.Quill) {e} (he : e ≤ c.profile.dim) :
    -(z.m : ℤ) + ∑ i, ((c.profile.dim - e) i : ℤ) =
      ((S.clock.totalDim / 2 : ℕ) : ℤ) - wordDim c.profile.word - ∑ i, (e i : ℤ) := by
  simp only [Pi.sub_apply, Nat.cast_sub (he _), Finset.sum_sub_distrib, total c, ← z.half]
  have h := z.half
  rw [Profile.totalDim, Fintype.sum_sum_type] at h
  simp only [Profile.panelDim_inr, Profile.panelDim_inl, ← wordDim_eq_sum] at h
  rw [← Nat.cast_sum]
  have equation {m w d : ℕ} {n : ℤ} (eq : 2 * m = w + d) :
      -(m : ℤ) + ((d : ℤ) - n) = ((2 * m / 2 : ℕ) : ℤ) - w - n := by omega
  exact equation h

/-- Choose literal path (perfection, with `PointSilk`), then use the creator
identification of `Parcel.marker`. Each exponent in the auxiliary box gives
a cycle `x`, of the corresponding degree for the middle slot. Inserting `x`
at the thin weight (any compact open V inside K) gives exactly the creator
state at the plaque. -/
public theorem creator [HaveLocale] [MarkActionLaws p l.ground.k S.n S.Emb]
    {z : c.Quill} {q : c.Ink} {v : c.Pavilion}
    (j : c.Jamboree z v q) (spec : c.Spec z q) :
    let m := S.clock.totalDim / 2
    let D := l.setting Unit
    letI := D.action
    ∃ _ : MarkProper p l.ground.k S.n S.Emb,
    2 * m = S.clock.totalDim ∧
      ∃ (s : c.Shoot (c.pleat z)) (h : s.X = (c.trim z).C.perfection p)
        (a : ℕ) (f : s.LabelPath a),
      s.toCenter = eqToHom h ≫ perfection.proj p _ ∧
      c.a.PointSilk p l.ground.k s.map ∧
      BProper f ∧ s.Traces f ∧
        ∀ e, e ≤ c.profile.dim →
          let x := (s.curlClass (c.profile.dim - e)).post f rfl
          x.HasDegree (m - (wordDim c.profile.word : ℤ) - ∑ i, (e i : ℤ)) ∧
            ∀ (t : S.FanMap) (V : Subgroup l.J) (co : IsCO V) (le : V ≤ l.unitK),
              MarkCH.act D.wtRep (j.flare.made e)
                (MarkCH.std D.wtRep (D.plaques.chip (t.small_panel l))) =
              MarkCH.inject D.wtRep x
                ((l.ground.Haar.real V : ℂ)⁻¹ • D.plaques.chip (t.small_thin l co le)) := by
  obtain ⟨_, mp, w, _⟩ := glossary c
  obtain ⟨s, h, perfect, point⟩ := Concrete.perfectShoot c (c.pleat z) (w.quill z)
  obtain ⟨a, f, proper, traces, bundle⟩ := (parcel c).marker j spec s
  refine ⟨mp, ?_, s, h, a, f, perfect, point, proper, traces, ?_⟩
  · rw [total c, ← z.half]; omega
  · have := w.postmarks
    intro e he
    obtain ⟨grade, state⟩ := bundle he
    rw [degree z he] at grade
    refine ⟨grade, fun t V co le => ?_⟩
    rw [t.std_thin l co le]
    exact state _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
