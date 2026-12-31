module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect.Square
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Generate
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Layer image

On a narrow layer in the source, factor the effective arrow and measure
the layer's charge as the charge of the image-piece. Same cut-on-fiber
method as `Lens.split`, here retaining more data and with the two
cases of the measuring rule.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect

open CategoryTheory Limits
open scoped ZeroObject

variable {C D : TriCat.{0}} {E : Type} [AddCommMonoid E]

@[expose] public section

/-- One layer after applying F. -/
def Layer (p : Price D) (r : D → ℂ) {H H' : D} (h : H ⟶ H') (b : ℝ) (q : ℂ) : Prop :=
  ∃ (S T U V B : D) (s : S ⟶ H) (u : H ⟶ U) (v : V ⟶ H') (t : H' ⟶ T)
    (f : S ⟶ B) (g : B ⟶ T),
    D.tri s u ∧ D.tri v t ∧
    p.High (b - 0.18) S ∧ p.Low (b + 0.18) T ∧
    p.Low (b - 0.14) U ∧ p.High (b + 0.14) V ∧
    f ≫ g = s ≫ h ≫ t ∧ Partition p b f g ∧ r B = q

structure Account (p : Price D) (r : D → ℂ) {H H' : D} (h : H ⟶ H') (q : ℝ → ℂ) (z : ℂ)
    : Prop where
  left : ∃ a, ∀ x ≤ a, q x = z
  right : ∃ a, ∀ x, a ≤ x → q x = 0
  layer (b) : Layer p r h b (q (b - 0.16) - q (b + 0.16))

def Reads (A : Action C E) (P : Price C) (e : E) (Q : C → ℂ) (F : C ⥤ D) (r : D → ℂ)
    (Y : C) : Prop :=
  (∃ e' : E, P.Sends P (A.T e') 0.005 ∧ A.liftId.Kill (e + e') Y ∧
    C.AddOn (A.liftId.Supported (e + e')) Q ∧
    ∀ X, A.liftId.Kill e' X → Q X = r (F.obj X)) ∨
  (IsCharge Q ∧ ∀ X, Q X = r (F.obj X))

end

private abbrev lens (A : Action C E) (P : Price C) : A.liftId.Lens where
  P := P
  Q := P
  display := ⟨TriCat.exact_id _, fun _ => rfl, fun _ _ => id, fun _ _ => id⟩

variable {A : Action C E} {P : Price C} {p : Price D} {e : E} {F : C ⥤ D}
    {Q : C → ℂ} {r : D → ℂ} {Y : C} {b : ℝ}
    (send : P.Sends P (A.T e) 0.005)
    (vanish : ∀ X, A.liftId.Kill e X → Q X = 0)

include send

private lemma Reads.retain {a b} (rule : Reads A P e Q F r Y)
    {H L} (t : C.ext H Y L) (h : P.High a H) (l : P.Low b L)
    (le : b + 0.01 ≤ a + 1) :
    Q Y = Q H + Q L ∧ Reads A P e Q F r H ∧ Reads A P e Q F r L := by
  rcases rule with ⟨e', send', kill, add, read⟩|all
  · have toll : (lens A P).Toll (e + e') 0.01 := by
      intro p X low
      obtain ⟨iso, _⟩ := A.add e e' X
      exact P.low_iso (P.low_mono (send'.low (send.low low)) (by linarith)) iso.symm
    obtain ⟨u, v⟩ := (lens A P).retain t h l toll le kill
    exact ⟨add u.supported kill.supported v.supported t,
      .inl ⟨e', send', u, add, read⟩, .inl ⟨e', send', v, add, read⟩⟩
  · exact ⟨all.1 t, .inr all, .inr all⟩

private lemma Reads.cut (rule : Reads A P e Q F r Y)
    {H L} (t : P.IsCut b H Y L) :
    Q Y = Q H + Q L ∧ Reads A P e Q F r H ∧ Reads A P e Q F r L :=
  rule.retain send t.ext t.high t.low (by linarith)

include vanish

private lemma Reads.image {W} (rule : Reads A P e Q F r W)
    (band : P.Ioc (b - 0.16) (b + 0.16) W) :
    ∃ (B K Z : C) (f : W ⟶ B) (g : B ⟶ (A.T e).obj W) (i : K ⟶ W) (k : Z ⟶ B),
      f ≫ g = A.arrow e W ∧
      C.tri i f ∧ C.tri k g ∧ P.High (b - 0.5) K ∧ P.Low (b - 0.5) Z ∧
      Q W = r (F.obj B) := by
  obtain ⟨R, x, t⟩ := C.fiber (A.arrow e W)
  obtain ⟨K, Z, hk, hz, i, j, cut⟩ := P.exists_cut (b - 0.5) R
  obtain ⟨B, f, v⟩ := C.cone (i ≫ x)
  obtain ⟨k, g, s, _, fg⟩ := cut.oct t v
  have hi := P.high_right v.ext band.1 hk (by linarith)
  have lo := P.low_ext s.ext (P.low_mono hz (by linarith)) (send.low band.2)
  have killK : A.liftId.Kill e K := by
    refine (lens A P).kills_left v hk lo (δ := 0.005) send.low (by linarith) ?_
    change (i ≫ x) ≫ A.arrow e W = 0
    rw [Category.assoc, t.comp, comp_zero]
  refine ⟨B, K, Z, f, g, i ≫ x, k, fg, v, s, hk, hz, ?_⟩
  rw [(rule.retain send v.ext hk lo (by linarith)).1, vanish K killK, zero_add]
  rcases rule with ⟨e', send', kill, _, read⟩|all
  · have zero : g ≫ A.arrow e' _ = 0 := by
      apply P.desc_ext v hk (P.low_mono (send'.low (send.low band.2)) (by linarith))
      rw [← Category.assoc, fg, comp_zero]
      exact Lift.map_chain kill
    rw [A.naturality] at zero
    exact read _ ((A.exact e' s).lift_zero
      (P.orth hi (P.low_mono (send'.low hz) (by linarith))) zero)
  · exact all.2 _

public lemma account (ex : TriCat.Exact F) (sf : P.Sends p F 0.005)
    (rule : Reads A P e Q F r Y) :
    Account p r (F.map (A.arrow e Y)) (fun x => Q (P.upper x Y)) (Q Y) := by
  obtain ⟨left, right, high, low⟩ := P.bounded Y
  refine ⟨⟨left, fun a ha => ?_⟩, ⟨right, fun a ha => ?_⟩, ?_⟩
  · have z := P.lower_zero (P.high_mono high ha)
    exact ((rule.cut send (P.cut a Y)).1.trans (by
      rw [vanish _ (Lift.kill_zero z), add_zero])).symm
  · exact vanish _ (Lift.kill_zero (P.upper_zero (P.low_mono low ha)))
  intro b
  let a := b - 0.16
  let c := b + 0.16
  let S := P.upper a Y
  let U := P.lower a Y
  let V := P.upper c Y
  let W := P.piece a c Y
  have hs : P.IsCut (b - 0.16) S Y U := P.cut _ _
  have hv : P.IsCut (b + 0.16) V S W := P.cut_upper (by dsimp [a]; linarith) Y
  obtain ⟨s, u, ts⟩ := hs.ext
  obtain ⟨i, j, tv⟩ := hv.ext
  obtain ⟨T, t, tt⟩ := C.cone (i ≫ s)
  obtain ⟨w, _, tw, jw, _⟩ := tv.oct ts tt
  have lt := P.low_ext tw.ext hv.low (P.low_mono hs.low (by linarith))
  obtain ⟨q, _, rw'⟩ := (rule.cut send hs).2.1.cut send hv
  obtain ⟨B, K, Z, f, g, _, _, fg, tf, tg, hk, hz, qm⟩ :=
    rw'.image send vanish (P.piece_ioc (b - 0.16) (b + 0.16) Y)
  refine ⟨_, _, _, _, _, _, _, _, _, F.map (j ≫ f), F.map (g ≫ (A.T e).map w), ex ts,
    ex (A.exact e tt), sf.ge (P.high_ge hs.high) (by linarith),
    p.low_mono (sf.low (send.low lt)) (by linarith),
    p.low_mono (sf.low hs.low) (by linarith),
    sf.ge (send.ge (P.high_ge hv.high)) (by linarith), ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← F.map_comp, ← F.map_comp, ← F.map_comp,
      Category.assoc, ← Category.assoc f, fg, ← A.naturality,
      ← Category.assoc, ← jw, Category.assoc, A.naturality]
  · obtain ⟨X, _, tx⟩ := C.fiber (j ≫ f)
    have h := P.high_ext (tv.coct_ext tf tx) (P.high_mono hv.high (by linarith)) hk
    exact ⟨_, _, ex tx, sf.ge (P.high_ge h) (by linarith)⟩
  · obtain ⟨X, _, tx⟩ := C.fiber (g ≫ (A.T e).map w)
    obtain ⟨U', st⟩ := C.exists_loop U
    obtain ⟨_, pre⟩ := tw.rot' st
    have lo : P.Low (b - 1) U' := P.low_shift st hs.low (by linarith)
    have h := P.low_ext (tg.coct_ext (A.exact e pre) tx) hz
      (P.low_mono (send.low lo) (by linarith))
    exact ⟨_, _, ex tx, p.low_mono (sf.low h) (by linarith)⟩
  · change r (F.obj B) = Q S - Q V
    rw [q, qm, add_sub_cancel_left]

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect
