module

public import OAI.NumberTheory.Langlands.Probe.Pencil
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
import OAI.NumberTheory.Langlands.Probe.Tuned
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Projective presentation theorem (seam)
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG Pencil

variable {T A : DGCat.{0}} [Stable T] [Stable A]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {d : ι → ℕ} {e : κ → ℕ}
  {α : Pencil d T} {z : ι → ℂ}
  {P : Price A.triCat}

/-- Link consequences and price induced from a pencil. -/
structure Pencil.Spotlight (α : Pencil d T) (z : ι → ℂ)
    (P : Price A.triCat) (Q : Price (cat ℚ d A).triCat) : Prop where
  displayed : ∃ V : Price (T ⇉ A).triCat, V.Complete ∧ V.Display Q (restrict α A).h
  cross_high {κ : Type} [Fintype κ] {e : κ → ℕ} {β : Pencil e T} {w W} :
    Linked α z β w → Model e (tests ℚ e A) P W → w ∈ upper →
    ∀ {X : Enh T A} {p}, Q.High p (X.comp α) → (W w).High p (X.comp β)
  cross_low {κ : Type} [Fintype κ] {e : κ → ℕ} {β : Pencil e T} {w W} :
    Linked β w α z → Model e (tests ℚ e A) P W → w ∈ upper →
    ∀ {X : Enh T A} {p}, Q.Low p (X.comp α) → (W w).Low p (X.comp β)

class PencilAPI : Prop where
  spotlight {T A : DGCat.{0}} [Stable T] [Stable A]
    {ι : Type} [Fintype ι] {d : ι → ℕ}
    {α : Pencil d T} {z : ι → ℂ}
    {P : Price A.triCat} {V} :
    At α z → P.Complete → Model d (tests ℚ d A) P V →
      Spotlight α z P (V z)

namespace Pencil

variable [PencilAPI] [PricingAPI]

namespace At

variable (h : At α z) (P : {p : Price A.triCat // p.Complete})

include h
lemma spotlight : Spotlight α z P.val (Probe.price d P z) :=
  PencilAPI.spotlight h P.property (Probe.model d P)

/-- Price induced by the pencil, at a parameter. -/
def price : Price (T ⇉ A).triCat := (h.spotlight P).displayed.choose

lemma complete : (h.price P).Complete := (h.spotlight P).displayed.choose_spec.1

lemma display : (h.price P).Display (Probe.price d P z) (restrict α A).h :=
  (h.spotlight P).displayed.choose_spec.2

lemma high {X : Enh T A} {p} :
    (h.price P).High p X ↔ (Probe.price d P z).High p (X.comp α) :=
  (h.display P).high_iff.symm

lemma low {X : Enh T A} {p} :
    (h.price P).Low p X ↔ (Probe.price d P z).Low p (X.comp α) :=
  (h.display P).low_iff.symm


variable {β : Pencil e T} {w : κ → ℂ}

lemma cross_high (l : Linked α z β w) (hw : w ∈ upper) {X : Enh T A} {p} :
    (Probe.price d P z).High p (X.comp α) → (Probe.price e P w).High p (X.comp β) :=
  (h.spotlight P).cross_high l (Probe.model e P) hw

lemma cross_low (l : Linked β w α z) (hw : w ∈ upper) {X : Enh T A} {p} :
    (Probe.price d P z).Low p (X.comp α) → (Probe.price e P w).Low p (X.comp β) :=
  (h.spotlight P).cross_low l (Probe.model e P) hw

lemma high_iff (k : At β w) (l : Linked α z β w) (l' : Linked β w α z)
    {X : Enh T A} {p} :
    (h.price P).High p X ↔ (k.price P).High p X := by
  rw [high, high]
  exact ⟨h.cross_high P l k.mem, k.cross_high P l' h.mem⟩

lemma low_iff (k : At β w) (l : Linked α z β w) (l' : Linked β w α z)
    {X : Enh T A} {p} :
    (h.price P).Low p X ↔ (k.price P).Low p X := by
  rw [low, low]
  exact ⟨h.cross_low P l' k.mem, k.cross_low P l h.mem⟩

end At

variable (A) in
lemma Positive.priced (h : Positive α) : Priced d (eyes α A) := by
  intro P
  have ex (z : ι → ℂ) : ∃ V : Price (T ⇉ A).triCat, V.Complete ∧
      (z ∈ upper → V.Display (Probe.price d P z) (restrict α A).h) := by
    by_cases hz : z ∈ upper
    · exact ⟨_, (h.atParam hz).complete P, fun _ => (h.atParam hz).display P⟩
    · have k : (fun _ : ι => Complex.I) ∈ upper := fun _ => by simp
      exact ⟨_, (h.atParam k).complete P, fun u => (hz u).elim⟩
  choose V complete display using ex
  exact ⟨V, (Probe.model d P).tuned (restrict α A).h.obj
    (fun z hz => Tuned.display (display z hz))
    (fun _ _ => Tuned.refl _ _) (eyes_exact α A) complete⟩

end Pencil
end OAI.NumberTheory.Langlands.Probe
