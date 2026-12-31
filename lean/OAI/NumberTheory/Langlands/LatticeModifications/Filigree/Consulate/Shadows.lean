module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Consulate.Register

/-!
Shadow rehearsal: at an active tier see a shadow active year
for each donor tending to participate. Since sigil supports stabilize,
a fixed aperture belt can serve there, after a small rate increase:
qty is within the live facet where outer capacity allows this.
Activation remains at the original unary face; colors off the
support can be easily padded.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply KH _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {W : WireSys B.N} {Rows M : Type}

open PIT
open scoped _root_.Topology

namespace Consulate

variable {I : Type} {U : UFrame I} {d : Deck U} {A : I → Tokens} {q b : ℚ}
  {f : Face} {x : Qty}

section
omit [GenericKit] [VelocityKit] [Serre.Available]

private lemma freeze {w : I → Face} (sub : ∀ᶠ i in U.f, w i ⊆ f) :
    ∃ f', ∀ᶠ i in U.f, w i = f' := by
  by_contra h
  have h : ∀ᶠ i in U.f, ∀ k ∈ (f.powerset : Set Face), ¬ w i = k :=
    (eventually_all_finite f.powerset.finite_toSet).mpr
      fun k _ => Ultrafilter.eventually_not.mpr (not_exists.mp h k)
  obtain ⟨i,a,b⟩ := (h.and sub).exists
  exact a _ (Finset.mem_powerset.mpr b) rfl

private lemma window (v : d.Valid) (h : Load d f x A) (qp : 0 < q) (l : XP.Live f q x b)
    (bp : 0 < b) :
    ∃ f' : Face, f'.Nonempty ∧ ∀ᶠ i in U.f,
      (glyph d A i).forget.face = f' ∧
      qty (glyph d A i).forget ≤ 4 * ↑(∑ c ∈ f, x c) := by
  have recp := h.receipts v
  obtain ⟨f',e⟩ := freeze (w := fun i => (A i).pay.face) (f := f)
    (recp.mono fun _ r => r.on.face)

  refine ⟨f',?_,?_⟩
  · obtain ⟨i,r,g⟩ := (recp.and e).exists
    rw [← g]
    exact (nonempty_badges (r.live qp.le l) bp).image _
  · let s (x : Qty) : ℝ := ↑(∑ c ∈ f, x c)
    have c : Continuous s := by fun_prop
    have p : 0 < s x := by
      have : 0 < ∑ c ∈ f, x c := pos_of_mul_pos_right (bp.trans_le l.le) qp.le
      exact Rat.cast_pos.mpr this
    have q := ((c.tendsto _).comp (h.pay_width v).tendsto).eventually_le_const
      (show s x < 4 * s x by linarith)
    filter_upwards [e,q,recp] with i ei le r
    rw [r.cash,Badges.forget_withZoom,qty_eq _ r.on.face]
    exact ⟨ei,le⟩

end

omit [VelocityKit] [Serre.Available]
variable {s : Consulate S W Rows M} {r : Rows}
  {D : Daylight S}
  {H : (i : Rows) → Legend.Patch (s.l i)}

lemma shadow {F' j}
    (under : d.Under F') (sub : f ⊆ F') (cov : d.Covers f) (slots : f.slots = {j})
    (h : Load d f x A) (qp : 0 < q) (l : XP.Live f q x b) (bp : 0 < b)
    (prints : s.Prints) (sound : (s.floor r).Sound D (H r))
    (iv : ∀ᶠ i in U.f, s.Invite r b (glyph d A i).forget) :
    ∃ (u : Terrain (s.l r) (fun _ => (s.rise r).y ())), ∃ C,
      Campaign (s.floor r) D (H r) d (fun _ => u) F' f j C ∧
      s.Activated U r b (glyph d A) (fun _ => u) ∧
      XP.Live f (4*(s.floor r).rate C) x b := by
  obtain ⟨f',ne,e⟩ := window under.valid h qp l bp
  obtain ⟨i,⟨hot,C,⟨belt,color⟩,qty⟩,e₀,le⟩ := (iv.and e).exists
  rw [e₀] at hot color
  obtain ⟨u,tint,pinned,fromX,fit⟩ := prints _ _ ne hot
  have cl : ∀ c, u.colors c ∈ C := by
    intro c
    obtain ⟨a,b,r⟩ := fromX c
    exact r ▸ color _ b
  refine ⟨u,C,⟨sound,⟨belt,slots,?_,?_⟩,sub,(fit _).const _,under,cov⟩,?_,?_⟩
  · exact Eventually.of_forall fun _ => pinned j
  · exact Eventually.of_forall fun _ c _ => cl c
  · filter_upwards [iv,e] with i h e'
    exact ⟨h,e'.1.symm ▸ tint⟩
  · refine ⟨l.white,bp.le,Rat.cast_le (K := ℝ) |>.mp ?_⟩
    refine qty.trans ?_
    unfold XP.cap
    rw [Rat.cast_mul, Rat.cast_mul,Rat.cast_ofNat,mul_comm (4:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left le (Rat.cast_nonneg.mpr (sound.pos _).le)

end Consulate

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
