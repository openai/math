module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Buffer
import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable literal pilots

Intersect countably many rectangular tests. If no finite subfamily
costs too much, we can satisfy each literally (eventually) while still
having total cost the supremum over finite tests. Applied via trial
pricing and switching finite cost formulas.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

section

variable (X : Cord d) [Rich X]

theorem cheap {a : Patch X} (ha : Thick a) : ∃ c, toll ⊤ a ≤ d.bill c := by
  obtain ⟨t,ht,h⟩ := ha
  obtain ⟨r,hr⟩ := Rich.has (X := X)
  exact ⟨_,(upper_toll h _).trans (band hr ht).le⟩

theorem thin_limit (A : ℕ → X.Cut) (hA : Antitone A) {c : ℝ}
    (hc : ∀ n, X.loss ⊤ (A n) ≤ d.bill c) :
    ∃ B : X.Cut, (∀ n, ∀ᶠ i in d.U.f, B i ≤ A n i) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n, toll (post X (A n)) (post X B) ≤ d.bill ε := by
  let S := {r | ∃ n, d.bill r ≤ X.loss ⊤ (A n)}
  let b := sSup S
  have bdd : BddAbove S := by
    refine ⟨c,?_⟩
    rintro r ⟨n,hn⟩
    exact Bud.bill_le.mp (hn.trans (hc n))
  have ne : S.Nonempty := ⟨0, 0, (map_zero _).trans_le (nonneg X _ _)⟩
  let p n i := gap ⊤ (A n i) / (d.scale i * X.unit i)
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have := (clear X).ci
  obtain ⟨f,hf,h⟩ := d.U.diagonal (P := fun n i => p n i < b + δ n) (by
    intro n
    apply Bud.tiny_lt
    by_contra! h
    have := le_csSup bdd (show b + δ n ∈ S from ⟨n,h⟩)
    exact (lt_add_of_pos_right b (by unfold δ; positivity : 0 < δ n)).not_ge this)
  let B : X.Cut := fun i => A (f i) i
  have small : X.loss ⊤ B ≤ d.bill b := by
    rw [←Bud.lot_const, Cord.loss,Desk.price,Bud.lot_le]
    intro ε he
    have k : Tendsto (δ ∘ f) d.U.f (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hf
    filter_upwards [h,k.eventually_le_const he] with i hi hi'
    exact (hi _ le_rfl).le.trans (add_le_add le_rfl hi')
  have all n : ∀ᶠ i in d.U.f, B i ≤ A n i :=
    (hf.eventually (eventually_ge_atTop n)).mono fun i hi => hA hi i
  refine ⟨B,all,fun ε he => ?_⟩
  obtain ⟨r,⟨n,hn⟩,k⟩ := exists_lt_of_lt_csSup ne (show b-ε < b from sub_lt_self _ he)
  refine ⟨n,?_⟩
  rw [step (show post X B ≤ _ from below X (all n))]
  exact (sub_le_sub small hn).trans (by rw [←map_sub]; exact Bud.mono_bill (by linarith))

end

theorem toll_lattice {X : Cord d} [Rich X] (a b c e : Patch X) :
    toll (a ⊔ b) (c ⊔ e) + toll (a ⊓ b) (c ⊓ e) ≤ toll a c + toll b e := by
  obtain ⟨A,rfl⟩ := present X a; obtain ⟨B,rfl⟩ := present X b
  obtain ⟨C,rfl⟩ := present X c; obtain ⟨E,rfl⟩ := present X e
  exact loss_lattice X A B C E

variable {Z M : Type} {l : LiftSeed Z M d} [Rich l.V] [Rich l.Y] [Rich l.Ym]

/-- Approximate a right-hand argument of toll by finite expressions,
in the direction useful for upper bounds. -/
def PaidBy (l : LiftSeed Z M d) [Rich l.V] [Rich l.Y] [Rich l.Ym]
    (a : Patch (l.V*l.Y)) (b : Patch (l.V*l.Ym)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : Tariff.Test Z Z, e.Fits l.safe ∧
    toll (post _ (e.eval l.inc l.sat)) a ≤ d.bill ε ∧ b ≤ post _ (e.eval l.inc l.alt)

namespace PaidBy

variable {a c : Patch (l.V*l.Y)} {b z : Patch (l.V*l.Ym)}

theorem inf (h : PaidBy l a b) (k : PaidBy l c z) : PaidBy l (a ⊓ c) (b ⊓ z) := by
  intro ε he
  obtain ⟨e,hf,u,w⟩ := h _ (half_pos he)
  obtain ⟨e',hk,v,y⟩ := k _ (half_pos he)
  refine ⟨.inf e e',by rw [Tariff.Test.Fits]; exact ⟨hf,hk⟩,?_,?_⟩
  · rw [Tariff.Test.eval,post_inf]
    have small := (toll_lattice ..).trans (add_le_add u v)
    rw [←map_add,add_halves] at small
    exact le_of_add_le_of_nonneg_right small (positive ..)
  · rw [Tariff.Test.eval,post_inf]
    exact inf_le_inf w y

theorem sup (h : PaidBy l a b) (k : PaidBy l c z) : PaidBy l (a ⊔ c) (b ⊔ z) := by
  intro ε he
  obtain ⟨e,hf,u,w⟩ := h _ (half_pos he)
  obtain ⟨e',hk,v,y⟩ := k _ (half_pos he)
  refine ⟨.sup e e',by rw [Tariff.Test.Fits]; exact ⟨hf,hk⟩,?_,?_⟩
  · rw [Tariff.Test.eval,post_sup]
    have small := (toll_lattice ..).trans (add_le_add u v)
    rw [←map_add,add_halves] at small
    exact le_of_add_le_of_nonneg_left small (positive ..)
  · rw [Tariff.Test.eval,post_sup]
    exact sup_le_sup w y

theorem peel (h : PaidBy l a b) {t} (ht : 0 ≤ t) : PaidBy l (lift t a) (lift t b) := by
  intro ε he
  obtain ⟨e,hf,u,w⟩ := h ε he
  refine ⟨.peel t e,by rw [Tariff.Test.Fits]; exact ⟨ht,hf⟩,?_,?_⟩
  · rw [Tariff.Test.eval,lift_post,←one_smul ℝ (toll ..)]
    exact ((slide _ t).pre_pair ..).trans u
  · rw [Tariff.Test.eval,lift_post]
    exact lift_le w

theorem exact (e : Tariff.Test Z Z) (h : e.Fits l.safe) :
    PaidBy l (post _ (e.eval l.inc l.sat)) (post _ (e.eval l.inc l.alt)) :=
  fun _ he => ⟨e,h,(toll_self _).trans_le (by simpa only [map_zero] using
    (Bud.mono_bill (U := d.U) he.le)),le_rfl⟩

end PaidBy

variable [GeneralizedBooleanAlgebra M] {g : Country Z M} {K : ℝ}

theorem transfer (hl : l.Valid g K) (e e' : Tariff.Test Z Z)
    (h : e.Fits l.safe) (h' : e'.Fits l.safe) :
    toll (post _ (e.eval l.inc l.sat)) (post _ (e'.eval l.inc l.sat)) =
      toll (post _ (e.eval l.inc l.alt)) (post _ (e'.eval l.inc l.alt)) :=
  hl.switches e e' h h'

theorem PaidBy.compare {a b} (h : PaidBy l a b) (hl : l.Valid g K)
    {f k} (hf : Fair f) (hk : Fair k) (hs : k = 0 ∨ l.safe k) :
    toll (box (buy l.inc f) (buy l.sat k)) a ≤ toll (buy l.trial (Tariff.toll f k)) b := by
  rw [bought_toll hl.rectangle hf hk]
  apply Bud.le_of_bill
  intro ε he
  obtain ⟨e,h',u,w⟩ := h ε he
  apply (tri _ _ _).trans (add_le_add _ u)
  simpa only [Tariff.Test.eval] using!
    (transfer hl (.rectangle f k) e (by rw [Tariff.Test.Fits]; exact ⟨hf,hk,hs⟩) h').trans_le
      (upper_toll w _)

private theorem limit (hl : l.Valid g K)
    (e : ℕ → Tariff.Test Z Z) (he : ∀ n, (e n).Fits l.safe)
    {b} (hb : Thick b) (ok : ∀ n, b ≤ post _ ((e n).eval l.inc l.alt)) :
    ∃ P, PaidBy l (post _ P) b ∧
      ∀ n, ∀ᶠ i in d.U.f, P i ≤ (e n).eval l.inc l.sat i := by
  let m : ℕ → Tariff.Test Z Z := Nat.rec (e 0) (fun n x => .inf x (e (n+1)))
  have step n : m (n+1) = .inf (m n) (e (n+1)) := rfl
  have fits n : (m n).Fits l.safe := by
    induction n with
    | zero => exact he _
    | succ n ih => rw [step,Tariff.Test.Fits]; exact ⟨ih,he _⟩
  have ok' n : b ≤ post _ ((m n).eval l.inc l.alt) := by
    induction n with
    | zero => exact ok _
    | succ n ih => rw [step,Tariff.Test.eval,post_inf]; exact le_inf ih (ok _)
  obtain ⟨c,hc⟩ := cheap _ hb
  obtain ⟨P,h,close⟩ := thin_limit _ (fun n => (m n).eval l.inc l.sat)
    (antitone_nat_of_succ_le (fun n => by rw [step,Tariff.Test.eval]; exact inf_le_left))
    (c := c) (fun n => by
      have v := (PaidBy.exact _ (fits n)).compare hl fair_zero fair_zero (.inl rfl)
      rw [bought hl.inc, bought hl.y.toRoot.toGood, box_top] at v
      exact v.trans ((both le_top (ok' n)).trans hc))
  refine ⟨P,fun ε he' => ?_, fun n => ?_⟩
  · obtain ⟨n,hn⟩ := close ε he'
    exact ⟨m n,fits n,hn,ok' n⟩
  · cases n with
    | zero => exact h 0
    | succ n =>
      specialize h (n+1)
      rw [step,Tariff.Test.eval] at h
      exact h.mono fun i hi => hi.trans inf_le_right

structure Pilot (l : LiftSeed Z M d) [Rich l.V] [Rich l.Y] [Rich l.Ym]
    (s : Stencil Z) (target : Fee (Z × Z)) (P : (l.V*l.Y).Cut) : Prop where
  admissible : s.Admissible l.safe
  trim (n) : ∀ᶠ i in d.U.f, (l.V*l.Y).delay (s.d n) P i ≤
    l.V.rect l.Y (l.inc.pay (s.fee n)) (l.sat.pay (s.sat n)) i
  paid : PaidBy l (post _ P) (buy l.trial target)

theorem pilot (hl : l.Valid g K) {s : Stencil Z} {target}
    (hs : s.Admissible l.safe) (ht : Fair target) (back : l.trial.Backs s target) :
    ∃ P, Pilot l s target P := by
  obtain ⟨P,paid,trim⟩ := limit hl
    (fun n => .peel (s.d n) (.rectangle (s.fee n) (s.sat n)))
    (fun n => by
      rw [Tariff.Test.Fits,Tariff.Test.Fits]
      exact ⟨hs.nonneg n,hs.fee n,hs.sat n,hs.safe n⟩)
    (rich_fee hl.trial ht) (fun n => by
      rw [Tariff.Test.eval,Tariff.Test.eval,lift_post,←lag_gc]
      have h := (post_le _).mpr (back n)
      rw [lag_post,post_buy,post_buy,Stencil.test,zero_add,
        bought_toll hl.rectangle (hs.fee n) (hs.sat n)] at h
      exact h)
  refine ⟨P,hs,fun n => ?_,paid⟩
  specialize trim n
  rw [Tariff.Test.eval,Tariff.Test.eval] at trim
  exact trim.mono fun i hi => Mor.push_le_iff.mpr hi

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
