module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
public import OAI.NumberTheory.Langlands.Probe.Lucent
public import OAI.NumberTheory.Langlands.PencilProbe
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Positive
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Xylight

open _root_.CategoryTheory DG Probe Dyadic

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {ι σ : Type} (S : Test ι) (d : σ → ℕ)
  (label : (σ → 𝔻) → ι → ℚ) (M : Metal)

abbrev Candidate := Diag (shape 𝔻 d) S.T

abbrev ray (β : Candidate S d) (x) := β.ob (corner d x)

/-- Candidate whose dyadic lines are packet lines with the prescribed labels. -/
def Eligible (β : Candidate S d) :=
  ∀ x, ∃ a : S.Packet, S.rank a = 1 ∧ S.label a = label x ∧
    Nonempty (ray S d β x ≅ S.gen.obj a)

abbrev along (β : Candidate S d) : Strict (S.Rep M.C) (cat 𝔻 d M.C) := β.pre M.C

section
variable [Fintype σ]

/-- Dyadic pencil recognition including display. -/
structure Shines (V : (σ → ℂ) → Price (S.Rep M.C).triCat) : Prop where
  exists_pencil : ∃ β, Eligible S d label β
  generates {β} : Eligible S d label β →
    ∀ s, S.T.triCat.Thick s → (∀ x, s (ray S d β x)) → ∀ X, s X
  ext_vanish {β} : Eligible S d label β →
    ∀ x y, S.cone.Pos (Lab.qr (label y) - Lab.qr (label x)) →
      ∀ n, n ≠ 0 →
        Subsingleton (ray S d β x ⟶ S.T.triCat.shift (ray S d β y) n)
  preview {β} : Eligible S d label β → Preview (along S d M β) M.price V
  unique {β} : Eligible S d label β →
    ∀ V', Preview (along S d M β) M.price V' → Set.EqOn V V' upper
  source : ∃ B, Preview (.id (cat 𝔻 d M.C)) M.price B
  display {β} : Eligible S d label β →
    ∀ B, Preview (.id _) M.price B → ∀ z ∈ upper, (V z).Display (B z) (along S d M β).h
end

variable {S d label M}

lemma Eligible.iso (r : S.Ranked) {β γ} (h : Eligible S d label β) (k : Eligible S d label γ) (x) :
    Nonempty (ray S d β x ≅ ray S d γ x) := by
  obtain ⟨a,ra,la,⟨ea⟩⟩ := h x
  obtain ⟨b,rb,lb,⟨eb⟩⟩ := k x
  obtain ⟨e⟩ := r.iso (la.trans lb.symm) (ra.trans rb.symm)
  exact ⟨ea ≪≫ e ≪≫ eb.symm⟩

lemma Eligible.ext_vanish (g : S.Good) {β} (h : Eligible S d label β)
    (x y) (pos : S.cone.Pos (Lab.qr (label y) - Lab.qr (label x)))
    (n : ℤ) (ne : n ≠ 0) :
    Subsingleton (ray S d β x ⟶ S.T.triCat.shift (ray S d β y) n) := by
  obtain ⟨a,-,la,⟨ea⟩⟩ := h x
  obtain ⟨b,-,lb,⟨eb⟩⟩ := h y
  obtain ⟨e⟩ := TriCat.shift_iso (C := S.T.triCat) eb n
  constructor
  intro u v
  refine (cancel_epi ea.inv).mp ((cancel_mono e.hom).mp ?_)
  exact (g.concentrated a b (by rwa [la,lb]) n ne).elim ..

variable [Fintype σ] {V : (σ → ℂ) → Price (S.Rep M.C).triCat}

private lemma shines_of_lucent
    (r : Radiance d) (g : S.Good) (pc : M.price.Complete)
    {α : Pencil d S.T} (h : Eligible S d label (slice α))
    (p : Dyadic.Lucent α M.price V) :
    Shines S d label M V := by
  have preview {β} (k : Eligible S d label β) : Preview (along S d M β) M.price V :=
    p.preview.restrict_iso fun x X =>
      (show Enh S.T M.C from X).h.mapIso (h.iso g.toRanked k x).some
  exact ⟨⟨_,h⟩,
    fun k s th gen => p.generates s th fun x =>
      th.retract (h.iso g.toRanked k x).some.retract (gen x),
    fun k => k.ext_vanish g, @preview, fun k _ v => r.unique (preview k) v pc,
    r.preview pc, fun k _ b => r.display (preview k) b pc⟩

section

variable [RoofLaw] {s : Lab.Stencil σ ι} (p : S.Pencil d s)

/-- Packet line of a tester pencil. -/
abbrev packet (x) := p.f.obj (bundle d x)

lemma eye_eq :
    (Pencil.eyes p.probe M.C) =
      fun x => (S.atPacket M.C (packet p x)).h := by
  funext x
  exact congrArg (fun y : S.T.Obj => (vert M.C (K := S.T.bar) y).h) (p.probe_ob x)

lemma eligible_slice
    (lab : ∀ x, s.label (fun j => (x j).val) = label x) :
    Eligible S d label (slice p.probe) := by
  intro x
  let y := (Dyadic.inc σ).level x
  have ey : y = fun j => (x j).val := funext (fun j => show (x j).val + 0 = _ from add_zero _)
  exact ⟨packet p y, p.rank _, (p.label _).trans (ey.symm ▸ lab x),
    ⟨eqToIso ((beam_eq p.probe x).trans (p.probe_ob _))⟩⟩

lemma shines_of_pencil
    (r : Radiance d) (g : S.Good) (pc : M.price.Complete)
    (gen : Pencil.Generates p.probe)
    (h : View d (fun x => (S.atPacket M.C (packet p x)).h) M.price V)
    (lab : ∀ x, s.label (fun j => (x j).val) = label x) :
    Shines S d label M V := by
  rw [← eye_eq] at h
  exact shines_of_lucent r g pc (eligible_slice p lab) (r.lucent gen pc h)

end

variable [RoofLaw]

lemma generates_of_full {s : Lab.Stencil σ ι} (p : S.Pencil d s) (g : S.Ranked)
    (surj : Function.Surjective s.label) :
    Pencil.Generates p.probe := by
  intro _ t h
  refine S.generates t.toStable fun a => ?_
  obtain ⟨x,hx⟩ := surj (S.label a)
  apply g.thick_of_rank_pos t ((p.label _).trans hx) ((p.rank x).symm ▸ zero_lt_one)
  rw [← p.probe_ob]
  exact h x

lemma charter {d : ι → ℕ} [Fintype ι] (r : Radiance d)
    {V} (c : Licence.Charter d S M V) :
    Shines S d (fun x j => (x j).val) M V := by
  obtain ⟨_,axis,-,⟨p⟩⟩ := c.axis
  have lines : Licence.Lines S (packet p) :=
    fun x => ⟨p.rank _,(p.label _).trans (axis x)⟩
  exact shines_of_pencil p r c.tester c.coeff.complete
    (generates_of_full p c.tester.toRanked (fun x => ⟨_,axis x⟩))
    (c.model lines).toView (fun _ => axis _)

end OAI.NumberTheory.Langlands.LatticeModifications.Xylight
