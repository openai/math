module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Registrar

/-!
# Credit on the actual samples

Transfer rectangular estimates through a hereditary invoice principle,
extending that principle to masking (security estimates).
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {X Y Z : FB C} {H : ℝ}

variable {ε δ w v l u m p : ℝ}

/-- The whole bid–ask spread. Delivery need only be quoted for nontrivial asks,
but there we must also reserve the float cost `p` for the actual sample. -/
structure Registrar.Deal (f : Registrar X) (H : ℝ) (s : Strip X) (p l u ε : ℝ) : Prop where
  bid : f.Quotes H false s l ε
  ask : u < H → f.Quotes H true s (u-p) ε

variable {s : Strip X} {f : Registrar X}

lemma Registrar.Deal.weakens (d : f.Deal H s p l u ε) (h : ε ≤ δ) :
    f.Deal H s p l u δ :=
  ⟨d.bid.weaken h, fun lt => (d.ask lt).weaken h⟩

namespace Sash

variable (r : Sash X Y Z)

abbrev extend (f : Registrar X) : Registrar Z := r.pair f (.idle Y)

lemma box_deal (d : f.Deal H s p l u (ε*w)) (t : Strip Y)
    (hs : rk s ≤ w) (ht : rk t ≤ v) :
    (r.extend f).Deal H (r.box s t) p l u (ε*(w*v)) := by
  have g (h : Bool) (a : ℝ) (q : f.Quotes H h s a (ε*w)) :
      (r.extend f).Quotes H h (r.box s t) a (ε*(w*v)) := by
    rw [← add_zero a,← add_zero ε]
    exact r.pair_quotes q (by rw [zero_mul]; exact Registrar.idle_quotes ..) hs ht
  exact ⟨g _ _ d.bid, fun lt => g _ _ (d.ask lt)⟩

lemma box_blackout_idle {k : Strip X}
    (h : Blackout (genRed H s) (genRed H k) l (ε*w)) (t : Strip Y)
    (hs : rk s ≤ w) (ht : rk t ≤ v) :
    Blackout (genRed H (r.box s t)) (genRed H (r.box k ⊤)) l (ε*(w*v)) := by
  rw [← blind_bot,← add_zero l,← add_zero ε]
  exact r.box_blackout h (.free le_rfl (by rw [zero_mul])) hs ht

end Sash

/-- The actual sample conforms to a rectangle with a float price. -/
structure Floats (s : Strip X) (z : Sb (win H X)) (m p ε : ℝ) : Prop where
  shows : Exhibit H z m p ε
  canopy : gap z (genRed H s) ≤ ε

variable {z : Sb (win H X)}

private lemma inherit_invoice (d : f.Deal H s p l u ε)
    (h : Exhibit H z m p δ) (hs : z ≤ genRed H s) (hH : 0 ≤ H) :
    Invoice H ((f.winMap H).push z) m l u (δ + ε) := by
  have c : Sealed (f.image H s) l ε := d.bid
  refine ⟨?_,(c.sub ((f.winMap H).push_mono hs)).weaken le_rfl
    (le_add_of_nonneg_left h.err)⟩
  rcases lt_or_ge u H with lt|ge
  · have e := Exhibit.inherit (killed_win ..) h hs (thick_genRed ..)
      (f := f.winMap H) (d.ask lt)
    rwa [add_sub_cancel ..] at e
  · exact exhibit_of_pos (hH.trans ge) ((thick_push_le ..).trans h.cap)
      (add_nonneg h.err c.err) (fun lt => False.elim (ge.not_gt lt))

lemma Floats.invoice (h : Floats s z m p ε)
    (d : f.Deal H s p l u ε) (hH : 0 ≤ H) :
    Invoice H ((f.winMap H).push z) m l u (4*ε) := by
  have g : gap z (z ⊓ genRed H s) ≤ ε := by
    rw [gap,inf_left_idem]; exact h.canopy
  rw [show 4*ε = ε + ε + ε + ε by ring]
  refine (inherit_invoice d (h.shows.edit
    ((thick_mono inf_le_left).trans h.shows.cap) g) inf_le_right hH).edit
    ((thick_push_le ..).trans h.shows.cap) ?_ (((f.winMap H).gap_push ..).trans g)
  exact (gap_nonpos.mpr ((f.winMap H).push_mono inf_le_left)).trans h.shows.err

variable {ι : Type*} [Fintype ι]
  {s : ι → Strip X} {z : ι → Sb (win H X)} {k : Strip X}

lemma Registrar.Secure.weakens (q : f.Secure H s k ε) (h : ε ≤ δ) :
    f.Secure H s k δ :=
  let ⟨L,U,P,k,g⟩ := q
  ⟨L,U,P.mono le_rfl le_rfl le_rfl h,k,fun i => (g i).trans h⟩

theorem Registrar.Secure.credits (q : f.Secure H s k ε) {l u : ι → ℝ}
    (h : ∀ i, Floats (s i) (z i) m p ε) (d : ∀ i, f.Deal H (s i) p (l i) (u i) ε)
    (hH : 0 ≤ H) (he : 0 ≤ ε) :
    Credits H z (genRed H k) m l u (7*ε) := by
  obtain ⟨L,U,P,K,G⟩ := q
  let y i := z i ⊓ (genRed H (s i) ⊓ U)
  have g (i) : gap (z i) (y i) ≤ ε+ε := by
    rw [gap,inf_left_idem,← gap]
    refine (gap_triangle _ (genRed H (s i)) _).trans (add_le_add (h i).canopy ?_)
    rw [gap,inf_left_idem]; exact G i
  rw [show 7*ε = (ε+ε) + (ε + ((ε+(ε+ε))+ε)) by ring]
  refine Credits.edit (Credits.pardon (Credits.of_pays (f.winMap H) (killed_win ..)
    (pays_of_invoice ?_) ?_) (P.mono (s' := y) (fun _ => inf_le_right.trans inf_le_left)
      le_rfl le_rfl le_rfl) he) (fun i =>
        (gap_nonpos.mpr inf_le_left).trans (add_nonneg he he)) g
  · intro i
    exact inherit_invoice (d i) ((h i).shows.edit
      ((thick_mono inf_le_left).trans (h i).shows.cap) (g i))
      (inf_le_right.trans inf_le_left) hH
  · exact (inf_le_inf_right _ (Finset.sup_le fun _ _ =>
      inf_le_right.trans inf_le_right)).trans K

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
