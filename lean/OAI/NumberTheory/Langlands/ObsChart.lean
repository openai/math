module

public import OAI.NumberTheory.Langlands.Obs.OnArrow

/-!
# A chart trick for obtaining arrows compatible with specialization

When we have a *chart*, an isomorphism from a cut `p` to a wire
via an ambient arrow, this yields an inclusion wire → ambient
compatible along **any** observation where we still have a chart.
Also the dual trick (quotient chart).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Sb

variable {C : Ac} [Abel C] {X Y : C}

/-- Restriction is an isomorphism. -/
def Chart (p : Sb X) (a : Mor X Y) : Prop := (p.incl ≫ₐ a).IsIso

/-- Map to the quotient is an isomorphism. -/
def Cochart (p : Sb X) (b : Mor Y X) : Prop := (b ≫ₐ p.proj).IsIso

open Classical in
/-- Section from chart. -/
def slice (p : Sb X) (a : Mor X Y) : Mor Y X :=
  if h : (p.incl ≫ₐ a).IsIso then h.iso.inv ≫ₐ p.incl else 0

open Classical in
/-- Projection from quotient chart. -/
def coslice (p : Sb X) (b : Mor Y X) : Mor X Y :=
  if h : (b ≫ₐ p.proj).IsIso then p.proj ≫ₐ h.iso.inv else 0

variable {p : Sb X} {a : Mor X Y} {b : Mor Y X}

lemma Chart.section_seq (h : p.Chart a) : p.slice a ≫ₐ a = aid Y := by
  unfold Chart at h
  rw [slice, dite_eq_left h, Mor.seq_assoc]
  exact h.iso.inv_hom

lemma Cochart.seq_projection (h : p.Cochart b) : b ≫ₐ p.coslice b = aid Y := by
  unfold Cochart at h
  rw [coslice, dite_eq_left h, ← Mor.seq_assoc]
  exact h.iso.hom_inv

lemma Chart.range (h : p.Chart a) : (p.slice a).range = p := by
  unfold Chart at h
  rw [slice, dite_eq_left h, h.iso.inv_epic.range_seq, range_incl]

lemma Cochart.ker (h : p.Cochart b) : (p.coslice b).ker = p := by
  unfold Cochart at h
  rw [coslice, dite_eq_left h, h.iso.inv_monic.ker_seq, ker_proj]

lemma Chart.slice_iff (h : p.Chart a) (x y) :
    p.slice a y = x ↔ a x = y ∧ x ∈ p := by
  constructor
  · rintro rfl
    refine ⟨?_, h.range.le ?_⟩
    · rw [← Mor.seq_apply, h.section_seq, Mor.aid_apply]
    · exact ⟨_, rfl⟩
  · rintro ⟨rfl, hx⟩
    rw [← h.range] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [← Mor.seq_apply (p.slice a), h.section_seq, Mor.aid_apply]

lemma Cochart.coslice_iff (h : p.Cochart b) (x y) :
    p.coslice b x = y ↔ x - b y ∈ p := by
  conv_rhs => rw [← h.ker, Mor.mem_ker, Mor.map_sub, ← Mor.seq_apply, h.seq_projection,
    Mor.aid_apply, sub_eq_zero]

variable [Measured C]

lemma chart_iff :
    p.Chart a ↔ (len C).sb p = len C Y ∧ (len C).sb (a.push p) = len C Y := by
  rw [Chart, (len_faithful C).isIso_iff, Length.rk, Mor.range_seq, range_incl]
  exact ⟨fun ⟨h, e⟩ ↦ ⟨h.symm.trans e, e⟩, fun ⟨h, e⟩ ↦ ⟨e.trans h.symm, e⟩⟩

lemma cochart_iff :
    p.Cochart b ↔ (len C).sb p + len C Y = len C X ∧ (len C).sb (b.pull p) = 0 := by
  rw [Cochart, (len_faithful C).isIso_iff]
  have hx := (len C).ker_add_rk (b ≫ₐ p.proj)
  have hy := (len C).sb_add_quot p
  rw [Mor.ker_seq, ker_proj] at hx
  constructor
  · rintro ⟨e, f⟩
    rw [← e, f, hy]
    exact ⟨rfl, add_right_cancel ((hx.trans e.symm).trans (zero_add _).symm)⟩
  · rintro ⟨e, f⟩
    rw [f, zero_add] at hx
    exact ⟨hx, hx.trans (add_left_cancel (e.trans hy.symm))⟩

end Sb

namespace Obs

open bip

universe u

variable {C D E : Ac.{u}} [Abel D] [Measured D] [Abel E] [Measured E]
variable {F : AF C D} {G : AF C E} {o : Obs F.rankPP G.rankPP} {X Y : C} {p : Sb (F X)}

lemma Rel.slice {a : Mor (F X) (F Y)} {b : Mor (G X) (G Y)}
    (h : o.Rel a b) (ha : p.Chart a) (hb : (o.sb p).Chart b) :
    o.Rel (p.slice a) ((o.sb p).slice b) := by
  apply rel_of_le
  let P := F.graphSb (p.slice a)
  have e : ∀ x ∈ P, a (F.map snd x) = F.map fst x ∧ F.map snd x ∈ p :=
    fun _ hx ↦ (ha.slice_iff ..).mp hx
  have e₁ := h.check snd fst (fun x hx ↦ (e x hx).1)
  have e₂ := o.sb_inc snd (Mor.push_le_iff.mpr (fun {x} hx ↦ (e x hx).2))
  exact fun {x} hx ↦ (hb.slice_iff ..).mpr ⟨e₁ x hx, e₂ ⟨x, hx, rfl⟩⟩

lemma Rel.coslice {a : Mor (F Y) (F X)} {b : Mor (G Y) (G X)}
    (h : o.Rel a b) (ha : p.Cochart a) (hb : (o.sb p).Cochart b) :
    o.Rel (p.coslice a) ((o.sb p).coslice b) := by
  apply rel_of_le
  have hi : (F.map fst - (F.map snd ≫ₐ a)).push (F.graphSb (p.coslice a)) ≤ p := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Mor.sub_apply, Mor.seq_apply, ← ha.coslice_iff]
    exact hx
  have hg := ((o.rel_map fst).sub (h.pre snd)).inc hi
  intro x hx
  simpa only [AF.mem_graphSb, hb.coslice_iff, Mor.sub_apply, Mor.seq_apply] using hg ⟨x, hx, rfl⟩

end Obs
end OAI.NumberTheory.Langlands
