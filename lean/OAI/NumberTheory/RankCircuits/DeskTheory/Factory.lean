module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Family

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}

lemma Roll.left_price (hx : x.Roll) (hy : y.Roll) (v : Flavor K) (hT : T.Good) :
    (x.prod y).price v (pull Prod.fst T) = x.price v T + y.price v 0 := by
  simpa [Config.prod] using hx.price_prod hy v hT good_zero

lemma Roll.H_left (hx : x.Roll) (hy : y.Roll) {A : Type} (f : α → A) :
    (x.prod y).H (f ∘ Prod.fst) = x.H f := by
  unfold H
  rw [← pull_send, hx.left_price hy _ good_send, hy.cold_zero, add_zero]

lemma Roll.residual_left (hx : x.Roll) (hy : y.Roll) {A : Type} (f : α → A) :
    (x.prod y).residual (f ∘ Prod.fst) = (x.residual f).prod (y.attach 0) := by
  ext1
  · funext s; ext1
    · simp only [residual, attach_cfg, prod_shot, Shot.cfg_prod, prod_port, Config.prod,
        map_zero, add_zero, map_add]
      rw [← pull_send, ← pull_scale, pull_pull, pull_pull, add_right_comm]
      rfl
    · rw [residual_q, prod_shot, Shot.q_prod, hx.H_left hy, prod_shot, Shot.q_prod,
        residual_q, attach_q, hy.cold_zero, mul_zero, add_zero, add_right_comm]
  · rfl

lemma Roll.attaching_zero (hx : x.Roll) (s) : ((x.attach 0).shot s) = x.shot s.rest := by
  ext1 <;> simp [hx.cold_zero]

lemma price_lag (hx : x.Roll) (hy : y.Stock)
    (v : Flavor K) {T : Config S K (α × β)} (hT : T.Good) :
    (x.prod (y.attach 0)).price v T = (x.prod y).price v T := by
  have hz := (hy.attach good_zero).roll
  have d (s t) : x.duet (y.attach 0) T s t = x.duet y T s t.rest := by
    unfold duet
    rw [hy.roll.attaching_zero]
    rfl
  apply le_antisymm
  · apply ge_of_tendsto ((hx.prod hy.roll).tendsto v hT)
    filter_upwards [Clock.eventually_ge 0] with s hs
    have h := hx.price_duet hz v hT hs (cons_nonneg le_rfl hs)
    rw [d] at h
    exact h
  · apply ge_of_tendsto ((hx.prod hz).tendsto v hT)
    filter_upwards [Clock.eventually_ge 0] with s hs
    rw [← duet_diag, d]
    exact hx.price_duet hy.roll v hT hs ((parts_nonneg _).mp hs).2

lemma Stock.price_residual_left (hx : x.Stock) (hy : y.Stock) {A : Type} (f : α → A)
    (v : Flavor K) {T : Config S K (α × β)} (hT : T.Good) :
    ((x.prod y).residual (f ∘ Prod.fst)).price v T =
      ((x.residual f).prod y).price v T := by
  rw [hx.roll.residual_left hy.roll, price_lag (hx.residual f).roll hy v hT]

lemma Roll.H_ignore (hx : x.Roll) (hy : y.Roll)
    {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω''] {z : Reel C Ω'' γ} (hz : z.Roll)
    {A : Type} (f : α × γ → A) :
    ((x.prod y).prod z).H (fun a => f (a.1.1,a.2)) = (x.prod z).H f := by
  have i := ((prod_assoc_iso x y z).trans
    ((Iso.refl x).prod (prod_comm_iso y z))).trans (prod_assoc_iso x z y).symm
  exact (i.H ((hx.prod hz).prod hy) (f ∘ Prod.fst)).trans ((hx.prod hz).H_left hy f)

variable {A : Type} {n : ℕ}

abbrev copies (x : Reel C Ω α) (n : ℕ) := pi (fun _ : Fin n => x)
abbrev batch (n : ℕ) (f : α → A) (a : Fin n → α) (i : Fin n) := f (a i)
abbrev senders (n : ℕ) (f : α → A) : (Fin n → α) × β → Fin n → A :=
  batch n f ∘ Prod.fst

lemma Ready.copies (hx : x.Ready) (n : ℕ) : (x.copies n).Ready := Ready.pi (fun _ => hx)

lemma Ready.cls_copies (hx : x.Ready) (n : ℕ) : (hx.copies n).cls = n • hx.cls := by
  simpa using cls_pi (fun _ : Fin n => hx)

lemma Ready.cap_copies (hx : x.Ready) (n : ℕ) : n * hx.cap ≤ (hx.copies n).cap := by
  unfold Ready.cap
  rw [hx.cls_copies]
  exact Classes.credit.nsmul _ _

variable {f : α → A}

lemma batch_onto (hf : Function.Surjective f) : Function.Surjective (batch n f) := by
  intro a
  choose u hu using fun i => hf (a i)
  exact ⟨u,funext hu⟩

lemma Ready.senders_onto (_hy : y.Ready) (hf : Function.Surjective f) :
    Function.Surjective (senders (β := β) n f) := by
  intro a
  obtain ⟨w,h⟩ := batch_onto hf a
  obtain ⟨i⟩ := (inferInstance : Nonempty Ω')
  exact ⟨(w,y.port i),h⟩

lemma price_machine (hx : x.Ready) (hy : y.Ready) (v : Flavor K)
    {T : Config S K ((Fin n → α) × β)} (hT : T.Good) :
    (((x.copies n).prod y).residual (senders n f)).price v T =
      (((x.residual f).copies n).prod y).price v T := by
  rw [senders, (hx.copies n).price_residual_left hy.toStock _ v hT]
  have p : Chase (((x.residual f).copies n).prod y)
      (((x.copies n).residual (batch n f)).prod y) 0 0 := by
    simpa [Config.prod] using
      (chase_residual_pi (fun _ : Fin n => hx.roll) (fun _ => f)).prod (Chase.refl y)
  have q := p.price (((hx.residual f).copies n).roll.prod hy.roll)
    (((hx.copies n).residual _).roll.prod hy.roll) v good_zero hT
  rw [zero_add,add_zero] at q
  exact q.symm

def output (x : Reel C Ω α) (f : α → A) (n : ℕ) (y : Reel C Ω' β)
    (T : Config S K ((Fin n → α) × β)) :=
  ((x.copies n).prod y).flight (senders n f) T

namespace Ready

/-- The packet rate. -/
def rate (hx : x.Ready) (f : α → A) := (hx.residual f).cap - hx.cap

lemma rate_nonneg (hx : x.Ready) (f : α → A) : 0 ≤ hx.rate f :=
  sub_nonneg.mpr ((hx.residual_ext f).cap hx _)

section
variable (hx : x.Ready) (hf : Function.Surjective f) (hy : y.Ready)
variable {T : Config S K ((Fin n → α) × β)} (hT : T.Good)
include hx hf hy hT

lemma output_ext :
    Extension ((x.copies n).prod y) (x.output f n y T) (senders n f) :=
  ((hx.copies n).prod hy).flight_ext (hy.senders_onto hf) hT

lemma output_ready : (x.output f n y T).Ready :=
  ((hx.copies n).prod hy).flight (hy.senders_onto hf) hT

lemma output_e : (x.output f n y T).e = n * x.H f := by
  rw [output, (((hx.copies n).prod hy).flight_result (hy.senders_onto hf) hT).2,
    senders, (hx.copies n).roll.H_left hy.roll]
  simpa using H_tuple (fun _ : Fin n => hx.roll) (fun _ => f)

lemma output_dom {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω''] {z : Reel C Ω'' γ}
    (hz : z.Ready) {B : Type} (g : (Fin n → A) × γ → B) :
    ((x.output f n y T).prod z).H g ≤
      ((x.copies n).prod z).H (g ∘ Prod.map (batch n f) id) :=
  ((hx.output_ext hf hy hT).dom hz g).trans
    ((hx.copies n).roll.H_ignore hy.roll hz.roll (g ∘ Prod.map (batch n f) id)).le

lemma output_cap :
    n * hx.cap + hy.cap ≤ (hx.output_ready hf hy hT).cap :=
  (add_le_add (hx.cap_copies n) le_rfl).trans
    (((hx.copies n).cap_prod hy).trans ((hx.output_ext hf hy hT).cap _ _))

lemma output_pot :
    (x.output f n y T).pot 0 ≤ (((x.residual f).copies n).prod y).pot T :=
  (((hx.copies n).prod hy).flight_pot (hy.senders_onto hf) hT).trans
    (pot_congr (fun v => price_machine hx hy v hT)).le

lemma output_ht (ε : ℝ)
    (h : (((x.residual f).copies n).prod y).pot T ≤
      n * ((hx.residual f).cap + ε) + hy.cap) :
    (hx.output_ready hf hy hT).ht ≤ n * (hx.rate f + ε) := by
  unfold ht
  apply (sub_le_sub ((hx.output_pot hf hy hT).trans h) (hx.output_cap hf hy hT)).trans
  unfold rate
  exact le_of_eq (by ring)

end

lemma factory (hx : x.Ready) (hf : Function.Surjective f) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (y : Bundle C) (T : Config S K ((Fin n → α) × y.α)) (hT : T.Good),
      0 < n ∧ (hx.output_ready hf y.st.ready hT).ht ≤ n * (hx.rate f + ε) := by
  obtain ⟨n,y,hn,h⟩ := (hx.residual f).tight ε hε
  rw [← cls_copies, ← prod_cls, cls_budget] at h
  obtain ⟨T,hT,h'⟩ : ∃ T : Config S K ((Fin n → α) × y.α), T.Good ∧
      (((x.residual f).copies n).prod y.st.reel).pot T <
        n * ((hx.residual f).cap + ε) + y.st.ready.cap := by
    by_contra! h'
    exact h.not_ge (le_budget h')
  exact ⟨n,y,T,hT,hn,hx.output_ht hf _ hT ε h'.le⟩

end Ready

omit [NumberField K] in
lemma send_range (f : α → A) (d : ℝ) :
    send d (Set.rangeFactorization f) = (send d f : Config S K α) := by
  exact record_congr _ (fun _ _ => Subtype.ext_iff)

lemma H_range (f : α → A) : x.H (Set.rangeFactorization f) = x.H f := by
  unfold H
  rw [send_range]

lemma residual_range (f : α → A) :
    x.residual (Set.rangeFactorization f) = x.residual f := by
  unfold residual
  rw [send_range]

lemma Ready.cap_congr {y : Reel C Ω α} (h : x = y) (hx : x.Ready) (hy : y.Ready) :
    hx.cap = hy.cap := by cases h; rfl

lemma Ready.rate_range (hx : x.Ready) (f : α → A) :
    hx.rate (Set.rangeFactorization f) = hx.rate f :=
  congrArg (· - hx.cap) (cap_congr (residual_range f) _ _)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
