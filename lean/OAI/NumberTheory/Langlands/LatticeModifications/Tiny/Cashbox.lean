module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
public import OAI.NumberTheory.Langlands.Curtain
public import OAI.NumberTheory.Langlands.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.Probe.Show
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Change mint for a positive reading

On the probe aisle (primary road in applications), for a heart-valued
script, existence of an enhanced realization and its normalized
fare are independent of the good mint. Existence uses descent from
a common extension along a display. Positive FF over the extension
identifies realizations; then the probe comparison theorem compares
fares exactly.

No Mint or Price axioms on the script itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Rees DG _root_.CategoryTheory _root_.Filter Topology
open scoped Ac

set_option autoImplicit false

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
    {ι : Type} {d : ι → ℕ} {H : Heart}
    {u : S → Probe.Line ℚ d → Prop}

abbrev seating (u : S → Probe.Line ℚ d → Prop) : Aisle S where
  X := Probe.Line ℚ d
  K := Probe.shape ℚ d
  curtain := (Probe.spec ℚ d).curtain
  d := u

abbrev Show (S : Type) [SmallCategory S] [Preadditive S] [Linear ℚ S]
    (M : Metal) (d : ι → ℕ) :=
  Enh (cpx S) (Probe.cat ℚ d M.C)

abbrev stalls (u : S → Probe.Line ℚ d → Prop) {M : Metal} (X : Show S M d) :
    Pad u ⥤ M.C.Obj :=
  ((seating u).glance M.C).obj X

-- Heart not inferred from carrier. Take mint explicit.
def Printed (A : Mint H) (s : Pad u ⥤ H.C) (X : Show S A.metal d) : Prop :=
  Nonempty (stalls u X ≅ s ⋙ A.up)

section
variable {J : Type} [SmallCategory J]

private theorem ok_up (A : Mint H) (s : J ⥤ H.C) (j : J) :
    A.metal.ok ((s ⋙ A.up).obj j) :=
  (A.lift _).property

private theorem hush {M : Metal} {s t : J ⥤ M.C.Obj}
    (u : ∀ j, M.ok (s.obj j)) (v : ∀ j, M.ok (t.obj j)) :
    Quiet s t :=
  fun i j => (u i).noNeg (v j)

theorem sotto (A : Mint H) (s t : J ⥤ H.C) :
    Quiet (s ⋙ A.up) (t ⋙ A.up) :=
  hush (ok_up _ _) (ok_up _ _)

private theorem later {A : Mint H} {N : Metal}
    {f : A.metal.C ⟶ N.C} {r} (h : f.Shows A.metal.price N.price r)
    (s : J ⥤ H.C) (j) :
    N.ok (((s ⋙ A.up) ⋙ f.rep.h).obj j) :=
  ⟨h.high (ok_up A s j).1,h.low (ok_up A s j).2⟩

end

variable [Probe.PricingAPI] [Fintype ι]

abbrev tuition {M : Metal} (m : M.Good) (X : Show S M d) (z : ι → ℂ) (b : (cpx S).Obj) :=
  (M.tariff m d z).fare (X.ob b)

variable [Probe.ComparisonAPI]

private lemma tuition_post {M N : Metal} (m : M.Good) (n : N.Good)
    {f : M.C ⟶ N.C} {r} (h : f.Shows M.price N.price r)
    (X : Show S M d) {z} (hz : z ∈ Probe.upper) (b) :
    tuition n ((f.rep.post (Probe.shape ℚ d)).comp X) z b =
      r • tuition m X z b := by
  have e := Probe.shows_diag d m.complete n.complete h hz
  rw [← DMap.mk_rep f, DMap.diag_mk] at e
  refine Eq.trans ?_ (e.fare (X.ob b))
  exact (Price.fare_iso _ (DMap.objMk _ _)).symm

variable [MoritaLaw] {s : Pad u ⥤ H.C} {A B : Mint H}

private theorem linked {N : Metal} (n : N.Good)
    {f : A.metal.C ⟶ N.C} {g : B.metal.C ⟶ N.C} {r r'}
    (a : A.metal.Good) (b : B.metal.Good)
    (h : f.Shows A.metal.price N.price r) (k : g.Shows B.metal.price N.price r')
    (i : A.up ⋙ f.h ≅ B.up ⋙ g.h)
    (v : (seating u).Valid) (t : Pad.Bi s)
    {X} (x : Printed A s X) :
    ∃ Y, Printed B s Y ∧ ∀ z, z ∈ Probe.upper → ∀ c,
      r • tuition a X z c = r' • tuition b Y z c := by
  let p := (f.rep.post _).comp X
  let ip : stalls u p ≅ (s ⋙ B.up) ⋙ g.rep.h :=
    eqToIso ((seating u).glance_post X f.rep) ≪≫
      Functor.isoWhiskerRight x.some f.rep.h ≪≫ Functor.isoWhiskerLeft s i
  have w := hush (later k s) (later k s)
  have bi : Pad.Bi (s ⋙ B.up) := by
    constructor
    · intro e
      have := t.row e
      exact inferInstanceAs (((Pad.row _ e ⋙ s) ⋙ B.up).Additive)
    · intro e
      have := t.col e
      exact inferInstanceAs (((Pad.col _ e ⋙ s) ⋙ B.up).Additive)
  obtain ⟨Y,⟨y⟩⟩ := v.of_detect bi (sotto B s s)
    (fun _ : Unit => g.rep) (fun _ hh => k.isZero_iff.mp (hh ()))
    (fun _ => w) (fun _ => ⟨p,⟨ip⟩⟩)
  refine ⟨Y,⟨y⟩,fun z hz c => ?_⟩
  let q := (g.rep.post _).comp Y
  let iq : stalls u q ≅ (s ⋙ B.up) ⋙ g.rep.h :=
    eqToIso ((seating u).glance_post Y g.rep) ≪≫ Functor.isoWhiskerRight y _
  obtain ⟨e,_⟩ := v.quietFF.iso (w.of_iso ip.symm iq.symm) (ip ≪≫ iq.symm)
  rw [← tuition_post a n h X hz, ← tuition_post b n k Y hz]
  exact Price.fare_iso _ ((vert _ c).h.mapIso e)

theorem Printed.reprint [MintLaw] (v : (seating u).Valid) (t : Pad.Bi s)
    {r} (a : A.Good 1) (b : B.Good r)
    {X} (x : Printed A s X) :
    ∃ Y, Printed B s Y ∧ ∀ z, z ∈ Probe.upper → ∀ c,
      tuition b.metal Y z c = r • tuition a.metal X z c := by
  obtain ⟨_,n,_,_,h,k,⟨i⟩⟩ := H.master.common a
  obtain ⟨T,t₀,p⟩ := linked n a.metal H.master.metal k h i.symm v t x
  obtain ⟨_,n',_,_,h',k',⟨i'⟩⟩ := H.master.common b
  obtain ⟨Y,y,q⟩ := linked n' H.master.metal b.metal h' k' i' v t t₀
  simp only [one_smul] at p q
  exact ⟨Y,y,fun z hz c => by rw [p z hz c, q z hz c]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
