module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Canopy

/-! Line restriction expense. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Tape

variable {C : Ac} [Abel C] [Measured C] {ι κ : Type*} {X Y : C}

/-- A restrictive task can be passed back without increasing the expense. -/
lemma routes.restrict {S : Tape ι X} {T U : Tape κ Y} {e g}
    (h : S.routes T e g) (hle : U ≤ T) :
    ∃ V ≤ S, V.routes U e g ∧ S.mass - V.mass ≤ T.mass - U.mass := by
  obtain ⟨B,h₁,h₂⟩ := exists_cut hle
  refine ⟨S.cut (h.enc.pull B), cut_le .., ?_, ?_⟩
  · intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_cut.mp hf
    exact h₂ (mem_cut.mpr ⟨h.enc x,hx,funext (h.enc_read x)⟩)
  · have := gap_mono_left (le_top (a := h.enc.push ⊤)) B
    rw [Mor.gap_gc] at this
    refine le_trans ?_ (sub_le_sub_left (Tape.mass_le h₁) T.mass)
    rw [cut_mass, cut_mass]
    simpa [gap, mass] using this

lemma mass_zero {S : Tape ι X} (h : ∀ f ∈ S, f = 0) : S.mass = 0 :=
  have h0 : (0 : Mor S.src S.src).Monic :=
    fun _ _ _ => S.read_injective ((h _ (S.read_mem _)).trans (h _ (S.read_mem _)).symm)
  ((len C).rk_monic h0).symm.trans ((len C).rk_zero ..)

end Tape


namespace Mosaic

variable {L : Type} [AddCommGroup L] [Phases]
variable [Division] [TorsionData] [UnaryLaws] [PhaseLaws]
variable {C : Ac.{0}} [Space C] [Abel C] {X : C}
variable {a : Mosaic L X} {x : Axes L} {D : Mat} {u : Plane}

lemma surface_deck {f} (hf : f ∈ a.surface x D u) (h : D.IsSymm) (z) {l} (hl : Periods l) :
    f (z+l) = deck D u l z • f z := by
  have hs (z : Plane) (r) (hr : Period r) (p : Dir) :
      f (z + r • vp p) = deck D u (r • vp p) z • f z := by
    have := (a.law _).deck (a.line hf p z) 0 hr
    simpa [← deck_along _ _ _ _ hr, along_zero, along] using this
  obtain ⟨p,q,rfl⟩ := hl.decompose
  rw [deck_add h _ ((Periods.of_vp _).smul period_one) ((Periods.of_vp _).smul period_I),
    add_comm ((1:P) • vp p), ← add_assoc, hs _ _ period_one, hs _ _ period_I, mul_smul]

/-- Readout at a point of the quotient. -/
def spot (S : Tape Plane X) (w : Fin 2 → DeckMod) :=
  S.image (origin w)

variable {S : Tape Plane X} (hs : S ≤ a.surface x D u) (h : D.IsSymm)
include hs h

lemma image_le {z w : Plane} (e : redV z = redV w) : S.image z ≤ S.image w := by
  obtain ⟨l,hl,rfl⟩ := redV_eq e.symm
  intro y hy
  obtain ⟨f,hf,rfl⟩ := Tape.mem_image.mp hy
  rw [surface_deck (hs hf) h _ hl]
  exact Space.smul_mem _ (Tape.value_mem hf w)

lemma spot_eq (z) : spot S (redV z) = S.image z :=
  (image_le hs h (red_origin _)).antisymm (image_le hs h (red_origin _).symm)

variable [Measured C]

lemma spot_empty (hz : ∀ w, spot S w ≤ ⊥) : S.mass = 0 := by
  refine Tape.mass_zero fun _ hf => funext fun z => Sb.mem_bot.mp (hz (redV z) ?_)
  rw [spot_eq hs h]
  exact Tape.value_mem hf z

variable [LengthComplete C] (p : Dir) (z : Plane) {A : DeckMod → Sb X}
variable (ha : ∀ s, A (red s) = spot S (redV (along p z s)))
include ha

lemma spot_routes :
    S.routes ((a.ribbon (run x p)).cloud (deg D p) (twist D u p z) A)
      (along p z) (fun _ => aid _) := by
  refine Ribbon.routes_cloud ?_ ?_
  · intro f hf
    simpa [ribbon] using a.line (hs hf) p z
  · intro f hf s
    rw [ha, spot_eq hs h, Mor.aid_apply]
    exact Tape.value_mem hf _

lemma spot_read :
    A ≤ (a.ribbon (run x p)).inst.read (deg D p, twist D u p z) A := by
  intro t
  obtain ⟨s,rfl⟩ := red_surjective t
  rw [ha, spot_eq hs h, (a.law _).read_eq]
  simpa using (spot_routes hs h p z ha).image s

lemma spot_impose (B : DeckMod → Sb X) :
    let m := (a.ribbon (run x p)).inst.mass (deg D p, twist D u p z)
    ∃ V ≤ S, (∀ s, spot V (redV (along p z s)) ≤ B (red s)) ∧
      S.mass - V.mass ≤ m A - m (A ⊓ B) := by
  obtain ⟨V,hv,hr,hm⟩ := (spot_routes hs h p z ha).restrict
    (Ribbon.cloud_mono (inf_le_left (b := B)))
  refine ⟨V,hv,fun s => ?_,hm⟩
  rw [spot_eq (hv.trans hs) h]
  intro y hy
  obtain ⟨f,hf,rfl⟩ := Tape.mem_image.mp hy
  simpa using (Ribbon.cloud_mem (hr _ hf) s).2



end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
