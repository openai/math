module

public import OAI.NumberTheory.Langlands.Probe.Gauge
public import OAI.NumberTheory.Langlands.Probe.Meshes
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Transport of model fields along displays or objectwise numerical agreement
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Filter

variable {C D E A A' : TriCat.{0}}

/-- Objects indistinguishable in the estimates. -/
structure Tuned (P : Price C) (X : C) (Q : Price D) (Y : D) : Prop where
  charge : P.Z X = Q.Z Y
  mass : P.mass X = Q.mass Y
  high {p} : P.High p X ↔ Q.High p Y
  low {p} : P.Low p X ↔ Q.Low p Y
  lower (p) : P.mass (P.lower p X) = Q.mass (Q.lower p Y)
  upper (p) : P.mass (P.upper p X) = Q.mass (Q.upper p Y)

namespace Tuned

variable {P : Price C} {Q : Price D} {R : Price E} {X : C} {Y : D} {Z : E}

lemma refl (P : Price C) (X) : Tuned P X P X :=
  ⟨rfl,rfl,.rfl,.rfl,fun _ => rfl,fun _ => rfl⟩

lemma symm (h : Tuned P X Q Y) : Tuned Q Y P X :=
  ⟨h.charge.symm, h.mass.symm, h.high.symm, h.low.symm,
    fun p => (h.lower p).symm, fun p => (h.upper p).symm⟩

lemma trans (h : Tuned P X Q Y) (k : Tuned Q Y R Z) : Tuned P X R Z :=
  ⟨h.charge.trans k.charge, h.mass.trans k.mass, h.high.trans k.high,
    h.low.trans k.low, fun p => (h.lower p).trans (k.lower p),
    fun p => (h.upper p).trans (k.upper p)⟩

lemma ge (h : Tuned P X Q Y) {p} : P.Ge p X ↔ Q.Ge p Y := by
  simp only [Cuts.Ge, h.high]

lemma of_iso {X' : C} (e : Nonempty (X ≅ X')) : Tuned P X P X' where
  charge := P.Z_iso e.some
  mass := P.mass_iso e.some
  high := ⟨fun h => P.high_iso h e.some, fun h => P.high_iso h e.some.symm⟩
  low := ⟨fun h => P.low_iso h e.some, fun h => P.low_iso h e.some.symm⟩
  lower p := P.mass_iso (P.lower_iso p e.some).some
  upper p := P.mass_iso (P.upper_iso p e.some).some

lemma display {F : C ⥤ D} (h : P.Display Q F) (X) : Tuned P X Q (F.obj X) where
  charge := (h.charge X).symm
  mass := (h.mass X).symm
  high := h.high_iff.symm
  low := h.low_iff.symm
  lower p := by rw [Q.mass_iso (h.lower p X).some, h.mass]
  upper p := by rw [Q.mass_iso (h.upper p X).some, h.mass]

lemma close {P' Q' d} (F : C → D)
    (h : ∀ X, Tuned P X Q (F X)) (k : ∀ X, Tuned P' X Q' (F X))
    (c : Q.Close Q' d) : P.Close P' d where
  nonneg := c.nonneg
  disp :=
    ⟨fun _ _ a => (k _).high.mpr (c.disp.high ((h _).high.mp a)),
      fun _ _ a => (k _).low.mpr (c.disp.low ((h _).low.mp a))⟩
  mass X := by rw [(h X).mass, (k X).mass]; exact c.mass _
  error X := by rw [(h X).charge, (k X).charge, (h X).mass]; exact c.error _
  mass' X := by rw [(h X).mass, (k X).mass]; exact c.mass' _
  error' X := by rw [(h X).charge, (k X).charge, (k X).mass]; exact c.error' _

lemma continuousOn {S : Type*} [TopologicalSpace S] {s : Set S}
    {p : S → Price C} {q : S → Price D} (F : C → D)
    (h : ∀ z ∈ s, ∀ X, Tuned (p z) X (q z) (F X))
    (c : ContinuousOn q s) : ContinuousOn p s := by
  intro z hz
  apply Price.tendsto_iff.mpr
  intro d hd
  filter_upwards [self_mem_nhdsWithin, Price.tendsto_iff.mp (c z hz) d hd] with w hw close'
  exact close F (h z hz) (h w hw) close'

end Tuned

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
  {Γ : (ι → ℚ) → C ⥤ A} {Δ : (ι → ℚ) → D ⥤ A'}
  {P : Price A} {Q : Price A'}

section

variable {V : (ι → ℂ) → Price C} {W : (ι → ℂ) → Price D}
  (F : C → D)
  (price : ∀ z ∈ upper, ∀ X, Tuned (V z) X (W z) (F X))
  (corner : ∀ x X, Tuned P ((Γ x).obj X) Q ((Δ x).obj (F X)))
  (exact : ∀ x, TriCat.Exact (Γ x)) (complete : ∀ z, (V z).Complete)

include F price corner exact complete

lemma View.tuned (h : View d Δ Q W) : View d Γ P V where
  exact := exact
  complete := complete
  continuousOn := Tuned.continuousOn F price h.continuousOn
  charge X := by
    obtain ⟨p,b,a,w⟩ := h.charge (F X)
    exact ⟨p,b,fun x => (corner x X).charge.trans (a x),
      fun z hz => (price z hz X).charge.trans (w z hz)⟩
  eval_ge hz x a := (corner x _).ge.mpr (h.eval_ge hz x ((price _ hz _).ge.mp a))
  eval_low hz x a := (corner x _).low.mpr (h.eval_low hz x ((price _ hz _).low.mp a))
  eval_mass hz x := by
    obtain ⟨K,p,k⟩ := h.eval_mass hz x
    refine ⟨K,p,fun X => ?_⟩
    rw [(corner x X).mass, (price _ hz X).mass]
    exact k _

lemma Model.tuned (h : Model d Δ Q W) : Model d Γ P V where
  toView := h.toView.tuned F price corner exact complete
  recover_ge hz y a :=
    (price _ hz _).ge.mpr (h.recover_ge hz y (a.mono fun x => (corner x _).ge.mp))
  recover_low hz y a :=
    (price _ hz _).low.mpr (h.recover_low hz y (a.mono fun x => (corner x _).low.mp))
  recover_mass hz := by
    obtain ⟨s,K,p,k⟩ := h.recover_mass hz
    refine ⟨s,K,p,fun X e he a => ?_⟩
    rw [(price _ hz X).mass]
    refine k _ e he fun x hx => ?_
    rw [← (corner x X).mass]
    exact a x hx

end

variable {V : Price C} {W : Price D} {z : ι → ℂ}

lemma Funded.tuned {B} (h : Funded d B Δ Q W z) (F : C → D)
    (price : ∀ X, Tuned V X W (F X))
    (corner : ∀ x X, Tuned P ((Γ x).obj X) Q ((Δ x).obj (F X))) :
    Funded d B Γ P V z where
  eval {x _} b X := by
    rw [(price X).mass, (corner x X).mass]
    exact h.eval b (F X)
  near := h.near
  recover_lower x {_ _} hr hd X p {_} he a := by
    rw [(price X).lower]
    refine h.recover_lower x hr hd (F X) p he fun t ht => ?_
    rw [← (corner t X).lower]
    exact a t ht
  recover_upper x {_ _} hr hd X p {_} he a := by
    rw [(price X).upper]
    refine h.recover_upper x hr hd (F X) p he fun t ht => ?_
    rw [← (corner t X).upper]
    exact a t ht

lemma MeshAccuracy.tuned {Γ : (ι → ℤ) → C ⥤ A} {Δ : (ι → ℤ) → D ⥤ A'}
    {ε B} (h : MeshAccuracy d Δ Q W z ε B) (F : C → D)
    (price : ∀ X, Tuned V X W (F X))
    (corner : ∀ x X, Tuned P ((Γ x).obj X) Q ((Δ x).obj (F X)))
    (complete : V.Complete) :
    MeshAccuracy d Γ P V z ε B where
  complete := complete
  eval_ge x a := (corner x _).ge.mpr (h.eval_ge x ((price _).ge.mp a))
  eval_low x a := (corner x _).low.mpr (h.eval_low x ((price _).low.mp a))
  eval_mass {x _} b X := by rw [(corner x X).mass, (price X).mass]; exact h.eval_mass b (F X)
  recover_ge x a := (price _).ge.mpr (h.recover_ge x fun y b => (corner y _).ge.mp (a y b))
  recover_low x a := (price _).low.mpr (h.recover_low x fun y b => (corner y _).low.mp (a y b))
  recover_mass {x _} b X {_} he a := by
    rw [(price X).mass]
    refine h.recover_mass b (F X) he fun y hy => ?_
    rw [← (corner y X).mass]
    exact a y hy

lemma MeshMatch.tuned {F : C ⥤ A} {G : D ⥤ A'} {ε}
    (h : MeshMatch W Q G ε) (x : C → D)
    (price : ∀ X, Tuned V X W (x X))
    (corner : ∀ X, Tuned P (F.obj X) Q (G.obj (x X)))
    (exact : TriCat.Exact F) :
    MeshMatch V P F ε where
  exact := exact
  charge X := by rw [(corner X).charge, h.charge, (price X).charge]
  sends :=
    ⟨fun _ _ a => (corner _).ge.mpr (h.sends.ge ((price _).ge.mp a)),
      fun _ _ a => (corner _).low.mpr (h.sends.low ((price _).low.mp a))⟩
  cost X := by rw [(price X).mass, (corner X).mass]; exact h.cost _
  recover X := by rw [(price X).mass, (corner X).mass]; exact h.recover _

lemma Priced.of_equivalence {Δ : (ι → ℚ) → D ⥤ A} (h : Priced d Δ)
    (F : C ⥤ D) [F.IsEquivalence] (e : TriCat.Exact F)
    (exact : ∀ x, TriCat.Exact (Γ x))
    (corner : ∀ x X, Nonempty ((Γ x).obj X ≅ (Δ x).obj (F.obj X))) :
    Priced d Γ := by
  intro P
  obtain ⟨W, m⟩ := h P
  have r (z) := (W z).restricts_equivalence e
  exact ⟨_, m.tuned F.obj (fun z _ => Tuned.display (r z).display)
    (fun x X => .of_iso (corner x X)) exact
    (fun z => (r z).display.complete (m.complete z))⟩

lemma Priced.congr {Δ : (ι → ℚ) → C ⥤ A} (h : Priced d Δ)
    (iso : ∀ x, Nonempty (Γ x ≅ Δ x)) :
    Priced d Γ := by
  intro P
  obtain ⟨W,m⟩ := h P
  exact ⟨W, m.tuned id (fun _ _ _ => .refl ..) (fun x X => .of_iso ⟨(iso x).some.app X⟩)
    (fun x => (m.exact x).of_iso (iso x).some.symm) m.complete⟩

end OAI.NumberTheory.Langlands.Probe
