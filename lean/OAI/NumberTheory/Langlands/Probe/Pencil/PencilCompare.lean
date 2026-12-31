module

public import OAI.NumberTheory.Langlands.Probe.Repaint
public import OAI.NumberTheory.Langlands.Probe.PencilAPI
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Models from a pencil are canonically displayed, and inherit all effective estimates
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe.Pencil

open _root_.CategoryTheory DG

variable [ComparisonAPI] [PricingAPI]
  {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} {e : κ → ℕ}
  {T A : DGCat.{0}} [Stable A]
  {α : Pencil d T} {β : Pencil e T}
  {z : ι → ℂ} {w : κ → ℂ}
  (P : {p : Price A.triCat // p.Complete})
  {V : (ι → ℂ) → Price (T ⇉ A).triCat}

/-- Any view on the pencil evaluations is automatically displayed on probes. -/
lemma display (v : View d (eyes α A) P.val V) (hz : z ∈ upper) :
    (V z).Display (price d P z) (restrict α A).h :=
  v.display (model d P) _ ⟨(restrict α A).enh, ⟨eqToIso (Strict.enh_h _)⟩⟩
    (fun _ _ => Tuned.refl ..) hz


lemma funded [FundingAPI] (v : View d (eyes α A) P.val V) (hz : z ∈ upper) :
    Funded d (gauge d) (eyes α A) P.val (V z) z :=
  (Probe.funded d P hz).tuned _ (Tuned.display (display P v hz)) (fun _ _ => Tuned.refl ..)

lemma isModel (v : View d (eyes α A) P.val V) :
    Model d (eyes α A) P.val V :=
  (model d P).tuned _ (fun _ hz => Tuned.display (display P v hz))
    (fun _ _ => Tuned.refl ..) (eyes_exact α A) v.complete

variable [Stable T] [PencilAPI]

lemma At.eq (h : At α z) (v : View d (eyes α A) P.val V) :
    h.price P = V z :=
  (h.display P).unique (Pencil.display P v h.mem)


namespace Positive

variable (h : Positive α)

/-- The positive pencil price. -/
abbrev price : (ι → ℂ) → Price (T ⇉ A).triCat :=
  (h.priced A).price P

omit [ComparisonAPI] in
lemma model : Model d (eyes α A) P.val (h.price P) :=
  (h.priced A).model P

omit [ComparisonAPI] in
lemma complete (z) : (h.price P z).Complete := (h.model P).complete z

lemma display (hz : z ∈ upper) :
    (h.price P z).Display (Probe.price d P z) (restrict α A).h :=
  Pencil.display P (h.model P).toView hz

lemma funded [FundingAPI] (hz : z ∈ upper) :
    Funded d (gauge d) (eyes α A) P.val (h.price P z) z :=
  Pencil.funded P (h.model P).toView hz

variable {P} in
lemma send_high (hz : z ∈ upper) (hw : w ∈ upper) (link : Linked α z β w)
    {p} {X : Enh T A} (x : (h.price P z).High p X) :
    (Probe.price e P w).High p (X.comp β) :=
  (h.atParam hz).cross_high P link hw ((h.display P hz).high x)

variable {P} in
lemma send_low (hz : z ∈ upper) (hw : w ∈ upper) (link : Linked β w α z)
    {p} {X : Enh T A} (x : (h.price P z).Low p X) :
    (Probe.price e P w).Low p (X.comp β) :=
  (h.atParam hz).cross_low P link hw ((h.display P hz).low x)

end Positive
end OAI.NumberTheory.Langlands.Probe.Pencil
