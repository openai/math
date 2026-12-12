module

public import OAI.NumberTheory.Transcendence.Exponential.Heights.Certificate
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-!
# Uniform height comparison

Adelic boundedness of the price of any balanced pair of webs on a
projective scheme. Use chart certificates, choosing a sup-norm
coordinate at each point and place.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.Exponential.Heights

open Arith

def Tail (g : Emb qbar → ℝ) : Prop :=
  ∀ᶠ p in cofinite, ∀ v : Emb qbar, v.base = p → g v = 0

variable {ι : Type}

lemma Tail.logs [Finite ι] (z : ι → qbar) : Tail (fun v => v.logs z) := by
  obtain ⟨F,h,hF⟩ := ((eventually_all.mpr (fun i => fields_mem (z i))).and fields_number).exists
  let w (i) : F := ⟨z i, h i⟩
  have hf := Place.hasFiniteSupport_log_abvMax (Set.finite_range w)
  unfold Tail
  rw [eventually_cofinite]
  refine (hf.image Place.base).subset ?_
  intro p hp
  change ¬ ∀ v : Emb qbar, v.base = p → v.logs z = 0 at hp
  push Not at hp
  obtain ⟨v,hv,hne⟩ := hp
  refine ⟨(v.comap F.val.toRingHom).place, ?_, by simpa⟩
  simpa [Function.mem_support, Place.abvMax, Emb.logs, w] using hne

lemma Tail.add {g h} (hg : Tail g) (hh : Tail h) : Tail (fun v => g v + h v) :=
  (hg.and hh).mono fun _ hp v hv => by simp only [hp.1 _ hv,hp.2 _ hv,add_zero]

lemma Tail.sub {g h} (hg : Tail g) (hh : Tail h) : Tail (fun v => g v - h v) :=
  (hg.and hh).mono fun _ hp v hv => by simp only [hp.1 _ hv,hp.2 _ hv,sub_zero]

lemma Tail.arch (a : ℝ) : Tail (fun v => v.arch a) := by
  unfold Tail
  filter_upwards [eventually_cofinite_ne none] with p hp v hv
  simp [Emb.arch,hv,hp]

structure Cost (g : Emb qbar → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ g v
  light : Emb.light g
  tail : Tail g

lemma Cost.add {g h} (hg : Cost g) (hh : Cost h) : Cost (fun v => g v + h v) :=
  ⟨fun v => add_nonneg (hg.nonneg v) (hh.nonneg v), hg.light.add hh.light, hg.tail.add hh.tail⟩

lemma Cost.arch {a : ℝ} (ha : 0 ≤ a) : Cost (fun v => v.arch a) :=
  ⟨fun v => v.arch_nonneg ha, Emb.light_arch a, Tail.arch a⟩

lemma Cost.logsAff [Finite ι] (z : ι → qbar) : Cost (fun v => v.logsAff z) :=
  ⟨fun v => v.logsAff_nonneg (Set.finite_range _),
    Emb.light_logsAff (Set.finite_range _), Tail.logs _⟩

lemma Cost.majorant [Finite ι] {g : ι → Emb qbar → ℝ} (h : ∀ i, Cost (g i)) :
    ∃ f, Cost f ∧ ∀ i v, g i v ≤ f v := by
  let := Fintype.ofFinite ι
  have : ∀ s : Finset ι, Cost (fun v => ∑ i ∈ s, g i v) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => simpa using Cost.arch (le_refl (0 : ℝ))
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
  refine ⟨_, this .univ, fun i v => ?_⟩
  exact Finset.single_le_sum (f := fun j => g j v) (fun j _ => (h j).nonneg v) (Finset.mem_univ i)

lemma cost_eval (p : MvPolynomial ι qbar) :
    ∃ c, Cost c ∧ ∀ v : Emb qbar, ∀ z : ι → qbar, (∀ i, v.abv (z i) ≤ 1) →
      v.abv (MvPolynomial.eval z p) ≤ Real.exp (c v) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_,Cost.logsAff (fun _ : Unit => a), fun v z _ => ?_⟩
    rw [MvPolynomial.eval_C]
    exact v.abv_le_exp_logsAff (x := fun _ => a) (Set.finite_range _) ()
  | add p q ih jh =>
    obtain ⟨c,h,b⟩ := ih
    obtain ⟨d,k,b'⟩ := jh
    have h2 := Cost.arch (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    refine ⟨_,h2.add (h.add k), fun v z hz => ?_⟩
    rw [map_add]
    exact v.abv_add_le
      ((b v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (k.nonneg v))))
      ((b' v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (h.nonneg v))))
  | mul_X p i ih =>
    obtain ⟨c,h,b⟩ := ih
    refine ⟨c,h,fun v z hz => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (hz i)).trans (b v z hz)

variable {J : Type}

lemma cost_family [Finite J] (p : J → MvPolynomial ι qbar) :
    ∃ c, Cost c ∧ ∀ v : Emb qbar, ∀ z : ι → qbar, (∀ i, v.abv (z i) ≤ 1) →
      ∀ j, v.abv (MvPolynomial.eval z (p j)) ≤ Real.exp (c v) := by
  choose d h b using fun j => cost_eval (p j)
  obtain ⟨c,hc,h⟩ := Cost.majorant h
  exact ⟨c,hc,fun v z hz j => (b j v z hz).trans (Real.exp_le_exp.mpr (h j v))⟩

lemma ChartPoly.bound [Finite J] (P : ChartPoly qbar ι J) :
    ∃ c, Cost c ∧ ∀ v : Emb qbar, ∀ z : ι → qbar, (∀ i, v.abv (z i) ≤ 1) →
      P.Good z → |v.logs (P.vec z)| ≤ c v := by
  obtain ⟨c,h,b⟩ := cost_family P.poly
  obtain ⟨d,k,b'⟩ := cost_family P.dual
  have ha := Cost.arch (show (0 : ℝ) ≤ P.support.card by positivity)
  refine ⟨_,h.add (ha.add k),fun v z hz hg => abs_le.mpr ⟨?_,?_⟩⟩
  · have m := v.abv_sum_le_of_card
      (s := P.support) (f := fun j => MvPolynomial.eval z (P.dual j) * P.vec z j)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (fun j _ => v.abv_mul_le (b' v z hz j)
        (v.abv_le_exp_logs (Set.finite_range (P.vec z)) j))
    rw [hg, map_one, Real.one_le_exp_iff] at m
    linarith [h.nonneg v]
  · exact (v.logs_le hg.ne (b v z hz)).trans (le_add_of_nonneg_right ((ha.add k).nonneg v))

variable {X : Scheme.{0}}

def Web.Dominant (p : Web X) (x : X.pt qbar) (v : Emb qbar) (i : p.index) : Prop :=
  p.coords x i ≠ 0 ∧ ∀ j, v.abv (p.ratio x i j) ≤ 1

lemma Web.exists_dominant (p : Web X) (x : X.pt qbar) (v : Emb qbar) :
    ∃ i, p.Dominant x v i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (p.coords_ne x)
  have := p.nonemptyIndex x
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => v.abv (p.coords x i))
  have hpos := (v.abv.pos hj).trans_le (hi j)
  exact ⟨i,fun e => by simp [e] at hpos, fun k => by
    rw [ratio,map_div₀]
    exact (div_le_one hpos).mpr (hi k)⟩

lemma Certificate.bound {P : PrintPair X} {f : X ⟶ Sp qbar}
    {C : Web X} {i} (D : Certificate P f C i) :
    ∃ c, Cost c ∧ ∀ v : Emb qbar, ∀ x, f.pt x = Sp.pt (.id _) → C.Dominant x v i →
      |P.price (x.map v.hom)| ≤ c v := by
  obtain ⟨c,h,b⟩ := D.top.bound
  obtain ⟨d,k,b'⟩ := D.bot.bound
  refine ⟨_,h.add k, fun v x hx hi => ?_⟩
  obtain ⟨g,g',_⟩ := D.reads x hx hi.1
  rw [D.price _ x hx hi.1]
  exact (abs_sub _ _).trans (add_le_add (b _ _ hi.2 g) (b' _ _ hi.2 g'))

theorem PrintPair.price_bound {P : PrintPair X} (h : P.line = 1)
    (f : X ⟶ Sp qbar) [IsProjective f] :
    ∃ c, Cost c ∧ ∀ v : Emb qbar, ∀ x, f.pt x = Sp.pt (.id _) →
      |P.price (x.map v.hom)| ≤ c v := by
  obtain ⟨C,e⟩ := Web.exists_embeds f
  choose d k b using fun i => (Certificate.exists h e i).some.bound
  obtain ⟨c,hc,h⟩ := Cost.majorant k
  refine ⟨c,hc, fun v x hx => ?_⟩
  obtain ⟨i,hi⟩ := C.exists_dominant x v
  exact (b i v x hx hi).trans (h i v)

lemma abs_mean_le {g c : Emb qbar → ℝ} (hc : Emb.light c) (h : ∀ v, |g v| ≤ c v) :
    |Emb.mean qbar g| ≤ Emb.mean qbar c := by
  have hg := hc.mono (fun v => (h v).trans (le_abs_self _))
  refine abs_le.mpr ⟨?_, Emb.mean_mono hg hc (fun v => (abs_le.mp (h v)).2)⟩
  rw [← Emb.mean_neg]
  exact Emb.mean_mono hc.neg hg (fun v => (abs_le.mp (h v)).1)

theorem PrintPair.height_bound (f : X ⟶ Sp qbar) [IsProjective f]
    {P Q : PrintPair X} (h : P.line.Isomorphic Q.line) :
    ∃ B, ∀ x, f.pt x = Sp.pt (.id _) → |P.height x - Q.height x| ≤ B := by
  obtain ⟨u,hu⟩ := h
  let Z := ((single u).tensor P).difference Q
  have hz : Z.line = 1 := by simp [Z,hu]
  obtain ⟨c,hc,b⟩ := price_bound hz f
  refine ⟨Emb.mean qbar c, fun x hx => ?_⟩
  have : Z.height x = P.height x - Q.height x := by simp [Z]
  rw [← this, ← mean_price]
  exact abs_mean_le hc.light (fun v => b v x hx)

lemma Web.tail_price (p : Web X) (x : X.pt qbar) :
    Tail (fun v : Emb qbar => p.price (x.map v.hom)) := by
  simp only [price_map]
  exact Tail.logs _

lemma PrintPair.tail_price (P : PrintPair X) (x : X.pt qbar) :
    Tail (fun v : Emb qbar => P.price (x.map v.hom)) :=
  (P.top.tail_price x).sub (P.bot.tail_price x)

end OAI.NumberTheory.Transcendence.Exponential.Heights
