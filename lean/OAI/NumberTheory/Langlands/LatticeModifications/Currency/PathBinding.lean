module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Path
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Building a pairing

Finite solvability implies joint solvability (only requesting meetings
in the tube). This step is just linear compactness. We use germs of
values of the finite-family pairings and split off the constant germs;
the uniqueness of qualified readings forces agreement. We state the
gluing step generically first.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Filter

/-- Linear compactness step: given a family of bilinear forms, there's one
satisfying any value prescription that's eventually satisfied. -/
private theorem exists_combined
    {K X Y I : Type*} [Field K] [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] (f : Filter I) [f.NeBot]
    (b : I → X →ₗ[K] Y →ₗ[K] K) :
    ∃ a : X →ₗ[K] Y →ₗ[K] K, ∀ x y {P : K → Prop},
      (∀ {v w}, P v → P w → v = w) → (∀ᶠ i in f, P (b i x y)) → P (a x y) := by
  let c : K →ₗ[K] Germ f K := ⟨⟨fun z => (z : Germ f K), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨r, hr⟩ := c.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun _ _ h => Germ.const_inj.mp h)
  let g : (I → K) →ₗ[K] Germ f K := ⟨⟨fun z => (z : Germ f K), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let s := r.comp g
  refine ⟨LinearMap.mk₂ K (fun x y => s (fun i => b i x y)) ?_ ?_ ?_ ?_, ?_⟩
  · intros; rw [← map_add]; congr 1; ext; simp
  · intros; rw [← map_smul]; congr 1; ext; simp
  · intros; rw [← map_add]; congr 1; ext; simp
  · intros; rw [← map_smul]; congr 1; ext; simp
  intro x y P one h
  obtain ⟨i, hi⟩ := h.exists
  have e : g (fun j => b j x y) = c (b i x y) :=
    Germ.coe_eq.mpr (h.mono fun _ hj => one hj hi)
  change P (r (g _))
  rw [e, ← LinearMap.comp_apply, hr]
  exact hi

@[expose] public noncomputable section

open Emission Supply PIT Pair Pair.Illum DG Exchange.Borealis

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {c : Seal.Mode}
  {F G : Face} {m : f.records I}
  {u v : Qty → Prop} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (x : Bare e F m c u) (y : Bare e G m c v)

variable (d : Deal y.hall x.hall Z)

structure Meeting where
  p : Pose (.id _) x.venue.batch
  q : Pose (.id _) y.venue.batch
  k : Imprint p.wire q.wire Z
  gp : p.Good
  gq : q.Good
  pair : p.Paired q k d.swap.batch
  ip : InTube x p.price
  iq : InTube y q.price

abbrev BoothReadings (Ω : Z) (b : Form x y) : Prop :=
  ∀ (g : Booth x.hall.batch) (h : Booth y.hall.batch),
    g.Good → h.Good → ∀ {χ ψ}, CQuoted g.station (f.bank U) χ → CQuoted h.station (f.bank U) ψ →
      ColorReading g.station h.station (imprint g h d.swap.batch)
        (f.bank U) Ω χ ψ (b χ ψ)

variable {x y d}

abbrev Meeting.Read (z : Meeting x y d) (Ω : Z) (b : Form x y) : Prop :=
  ∀ χ ψ, z.p.CQuoted (f.bank U) χ → z.q.CQuoted (f.bank U) ψ →
    ColorReading z.p.station z.q.station z.k (f.bank U) Ω χ ψ (b χ ψ)

theorem exists_path_of_finite
    (play : d.Plays (f.bank U)) (Ω : Z)
    (sol : ∀ (ι : Type) [Finite ι] [Nonempty ι] (z : ι → Meeting x y d),
      ∃ b, (∀ i, (z i).Read Ω b) ∧ BoothReadings x y d Ω b) :
    ∃ b, Path x y d Ω b := by
  classical
  have stage (s : Finset (Meeting x y d)) :
      ∃ b, (∀ z ∈ s, z.Read Ω b) ∧ BoothReadings x y d Ω b := by
    cases isEmpty_or_nonempty s
    · refine ⟨(d.color (f.bank U) Ω).flip, fun z h => isEmptyElim (⟨z,h⟩ : s), ?_⟩
      exact fun _ _ hg hh _ _ qx qy => (play.canonical hg hh qx qy Ω).1
    · obtain ⟨n, ⟨iso⟩⟩ := Finite.exists_equiv_fin s
      have := iso.symm.nonempty
      obtain ⟨b, hb, hh⟩ := sol (Fin n) (fun i => (iso.symm i).val)
      refine ⟨b, fun z h => ?_, hh⟩
      simpa only [iso.symm_apply_apply] using hb (iso ⟨z,h⟩)
  choose b hb booths using stage
  obtain ⟨a,ha⟩ := exists_combined atTop b
  refine ⟨a, ?_, ?_⟩
  · intro p q k gp gq h ip iq χ ψ qx qy
    let z : Meeting x y d := ⟨p,q,k,gp,gq,h,ip,iq⟩
    refine ha χ ψ (P := ColorReading _ _ _ _ _ _ _) (fun hr => hr.unique qx qy) ?_
    filter_upwards [eventually_ge_atTop {z}] with s hs
    exact hb s z (hs (Finset.mem_singleton_self z)) χ ψ qx qy
  · intro g h hg hh χ ψ qx qy
    exact ha χ ψ (P := ColorReading _ _ _ _ _ _ _) (fun hr => hr.unique qx qy)
      (Eventually.of_forall fun s => booths s g h hg hh qx qy)

omit [GeneralizedBooleanAlgebra Z] in
theorem cross_of_bool
    (sol : ∀ (z : Bool → Meeting x y d),
      ∃ k, (z false).p.Paired (z true).q k d.swap.batch)
    {χ ψ χ' ψ'} (a : Payment x y d χ ψ) (b : Payment x y d χ' ψ') :
    Payment x y d χ ψ' := by
  obtain ⟨p,q,k,gp,gq,h,ip,iq,qx,-⟩ := a
  obtain ⟨p',q',k',gp',gq',h',ip',iq',-,qy⟩ := b
  obtain ⟨i,e⟩ := sol fun
    | false => ⟨p,q,k,gp,gq,h,ip,iq⟩
    | true => ⟨p',q',k',gp',gq',h',ip',iq'⟩
  exact ⟨p,q',i,gp,gq',e,ip,iq',qx,qy⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
