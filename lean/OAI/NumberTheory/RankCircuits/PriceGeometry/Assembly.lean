module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Interface
import OAI.NumberTheory.RankCircuits.PriceGeometry.Insert
import OAI.NumberTheory.RankCircuits.PriceGeometry.Crossing
import OAI.NumberTheory.RankCircuits.PriceGeometry.Landscape
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot Set WireGeometry
open scoped Classical

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
variable {d : Distance S}

def raw (S : Type) : Set (Distance S) :=
  {d | ∃ (K : Type) (_ : Field K) (v : AbsoluteValue K ℝ) (W : Finset S → ℝ)
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v), p.d = d}

lemma mem_raw (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v) : p.d ∈ raw S := ⟨K,inferInstance,v,W,p,rfl⟩

lemma d_eq (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v) : (QPrice.ofUnitPrice p).dist = p.d := by
  funext x y
  exact QPrice.ofPrice_width _ _ _ (by simp)


lemma eval_tendsto {ι : Type*} {l : Filter ι} {g : ι → Distance S}
    (hg : Tendsto g l (𝓝 d)) (x y : S) :
    Tendsto (fun i => g i x y) l (𝓝 (d x y)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg x) y

lemma tendsto_d (d : Distance S) (x y : S) :
    Tendsto (fun e => e x y) (𝓝[raw S] d) (𝓝 (d x y)) :=
  eval_tendsto (tendsto_id'.mpr nhdsWithin_le_nhds) _ _

lemma raw_pseudo (he : d ∈ raw S) : IsPseudo d := by
  obtain ⟨_,_,_,_,p,rfl⟩ := he
  exact p.isPseudo

lemma pseudo (hd : d ∈ closure (raw S)) : IsPseudo d := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hd
  have ev : ∀ᶠ e in 𝓝[raw S] d, IsPseudo e :=
    mem_of_superset self_mem_nhdsWithin fun _ => raw_pseudo
  exact ⟨fun x => tendsto_nhds_unique_of_eventuallyEq (tendsto_d d x x)
    tendsto_const_nhds (ev.mono (fun _ h => h.self x)),
    fun x y => tendsto_nhds_unique_of_eventuallyEq (tendsto_d d x y)
      (tendsto_d d y x) (ev.mono (fun _ h => h.comm x y)),
    fun x y z => le_of_tendsto_of_tendsto (tendsto_d d x z)
      ((tendsto_d d x y).add (tendsto_d d y z)) (ev.mono (fun _ h => h.triangle ..))⟩

def kd (site : Bool → Knot → S) (d : Distance S) (z : Grid Bool) :=
  d (site false (z false)) (site true (z true)) * log 2

lemma kd_tendsto (site : Bool → Knot → S) (d : Distance S) (z : Grid Bool) :
    Tendsto (fun e => kd site e z) (𝓝[raw S] d) (𝓝 (kd site d z)) :=
  (tendsto_d d _ _).mul_const _

lemma knot_convex (hd : d ∈ closure (raw S))
    (site : Bool → Knot → S) (length : Bool → ℝ) (hl : ∀ j, 0 ≤ length j)
    {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hs : ∀ j i k, d (site j i) (site j k) = |coord t i - coord t k| * length j) :
    kd site d (fun _ => M) ≤
    (1-t)*kd site d (fun _ => L) + t*kd site d (fun _ => R) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hd
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let f (z) := kd site d z + ε/2
  let b := (1-t)*kd site d (fun _ => L) + t*kd site d (fun _ => R) + ε
  have hf : (1-t)*f (fun _ => L) + t*f (fun _ => R) < b := by
    dsimp only [f, b]; linarith only [hε]
  let N := Layout.wire false true (Fin 2)
  let a := site false L
  obtain ⟨c,hc⟩ := (finite_range (fun jk : Bool × Knot =>
    max (vol (N.Leg jk.1)) (d a (site jk.1 jk.2)))).bddAbove
  obtain ⟨C,h0,hC⟩ := (exists_gt (max 0 c)).imp (fun _ h => max_lt_iff.mp h)
  have hb (j k) : vol (N.Leg j) < C ∧ d a (site j k) < C :=
    max_lt_iff.mp (lt_of_le_of_lt (hc ⟨(j,k),rfl⟩) hC)
  obtain ⟨η,hη,h⟩ := landscape ht hl hf h0.le
  have h₁ : ∀ᶠ e in 𝓝[raw S] d, ∀ j k, e a (site j k) ≤ C :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (tendsto_d d ..).eventually (ge_mem_nhds (hb j k).2)
  have h₂ : ∀ᶠ e in 𝓝[raw S] d, ∀ z, kd site e z ≤ f z :=
    eventually_all.mpr fun z => (kd_tendsto site d z).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  have h₃ : ∀ᶠ e in 𝓝[raw S] d, ∀ j, Near e (site j) t (length j) 0 η := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    refine (((tendsto_d d (site j i) (site j k)).sub_const _).abs.mul_const _).eventually
      (ge_mem_nhds ?_)
    simpa [hs]
  apply le_of_tendsto (kd_tendsto site d _)
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃] with e he he₁ he₂ he₃
  obtain ⟨K,_,v,W,P,rfl⟩ := he
  let p := QPrice.ofUnitPrice P
  have eq (z) : p.val (N.map (place site z)) (wire _ K) = ↑(kd site P.d z) := by
    simp only [N, Layout.wire, Layout.map_prod, Layout.map_atom]
    rw [p.val_wire]
    simp [place,p,d_eq,kd]
  have fin := h p site a
    (by rw [d_eq]; exact he₁ false L) (by rwa [d_eq]) 0 (by rwa [d_eq])
    0 (Drift.zero _ _) N (wire _ K)
    (fun j => by simpa using (hb j L).1.le)
    (fun z => by simpa only [eq,WithBot.coe_le_coe,Pi.zero_apply,zero_add] using he₂ z)
  simpa only [eq,WithBot.coe_le_coe,Pi.zero_apply,zero_add] using fin

lemma convex (hd : d ∈ closure (raw S)) (x y z X Y Z : S) (t : ℝ) (ht : t ∈ Icc 0 1)
    (hx : Between d x y z t) (hX : Between d X Y Z t) :
    d z Z ≤ (1-t)*d x X + t*d y Y := by
  have hp := pseudo hd
  rcases ht.1.eq_or_lt with rfl|ht₀
  · linarith only [hp.triangle z x Z, hp.triangle x X Z, hx.1,hX.1,hp.comm z x]
  rcases ht.2.eq_or_lt with rfl|ht₁
  · linarith only [hp.triangle z y Z, hp.triangle y Y Z, hx.2,hX.2,hp.comm Y Z]
  let site : Bool → Knot → S
    | false, L => x | false, R => y | false, M => z
    | true, L => X | true, R => Y | true, M => Z
  have hs (j) : Between d (site j L) (site j R) (site j M) t := by
    cases j
    · exact hx
    · exact hX
  let len (j) := d (site j L) (site j R)
  have hl (j) : 0 ≤ len j := by
    let := hp.space
    exact dist_nonneg (x:=site j L)
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
  rw [add_mul,mul_assoc,mul_assoc t]
  refine knot_convex hd site len hl ⟨ht₀,ht₁⟩ ?_
  intro j i k
  unfold len
  cases i <;> cases k
  all_goals simp only [coord, sub_zero, zero_sub, sub_self, abs_neg, abs_one, abs_zero,
    zero_mul, one_mul, hp.self, abs_of_pos ht₀, abs_of_pos (sub_pos.mpr ht₁)]
  · exact (hs j).1
  · exact hp.comm ..
  · rw [hp.comm, (hs j).2]
  · rw [hp.comm, (hs j).1]
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht₁), (hs j).2]

lemma laws (hd : d ∈ closure (raw S)) : WireLaws d where
  toIsPseudo := pseudo hd
  convex := convex hd
  crossing x y z w t u δ ht hu hl hr a b a' b' := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hd
    have conv (z w a b : S) (r : ℝ) :
        Tendsto (fun e => charge e x y z w a b t u r) (𝓝[raw S] d)
          (𝓝 (charge d x y z w a b t u r)) :=
      ((((tendsto_d d ..).add (tendsto_d d ..)).const_mul _).add
        (((tendsto_d d ..).add (tendsto_d d ..)).const_mul _)).add
          ((tendsto_d d ..).const_mul _)
    apply le_of_tendsto_of_tendsto
      (((tendsto_d d ..).const_mul _).add ((tendsto_d d ..).const_mul _))
      ((conv ..).max (conv ..))
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨_,_,_,_,p,rfl⟩ := he
    rw [← d_eq]
    exact crossing _ (fun _ => p.ultra.apply_intCast_le_one (by simp) (map_one _) (by intro x; simp))
      x y z w t u δ ht hu hl hr a b a' b'

lemma insert_raw (hd : d ∈ raw S) (a b : S) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ e ∈ raw (Option S), e.pull some = d ∧ Between e (some a) (some b) none t := by
  obtain ⟨_,_,_,_,p,rfl⟩ := hd
  obtain ⟨_,q,hq,be⟩ :=
    p.insert_many (fun _ : Unit => a) (fun _ => b) (fun _ => t) (fun _ => ht)
  refine ⟨_, mem_raw (q.pull (fun x => x.elim (.inr ()) Sum.inl)), ?_, ?_⟩
  · funext x y
    unfold Distance.pull
    rw [q.pull_d]
    exact hq.d x y
  · simp only [Between, q.pull_d]
    exact be ()

lemma insert_cl (hd : d ∈ closure (raw S)) (a b : S) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ e ∈ closure (raw (Option S)),
      e.pull some = d ∧ Between e (some a) (some b) none t := by
  obtain ⟨u,hu,hd⟩ := mem_closure_iff_ultrafilter.mp hd
  have h : ∀ᶠ e in (u:Filter (Distance S)),
      ∃ g ∈ raw (Option S), g.pull some = e ∧ Between g (some a) (some b) none t :=
    mem_of_superset hu fun _ he => insert_raw he a b t ht
  obtain ⟨g,hg⟩ := h.choice

  have hd' (x y) : Tendsto (fun e => g e (some x) (some y)) u.toFilter (𝓝 (d x y)) :=
    (eval_tendsto (tendsto_id'.mpr hd) x y).congr'
      (hg.mono fun _ h => congrFun (congrFun h.2.1.symm x) y)
  have ha (x : Option S) :
      ∃ r, Tendsto (fun e => g e (some a) x) u.toFilter (𝓝 r) := by
    cases x with
    | some x => exact ⟨_,hd' a x⟩
    | none =>
      exact ⟨_, ((hd' a b).const_mul t).congr' (hg.mono fun _ h => h.2.2.1.symm)⟩
  have lim (x y) : ∃ r, Tendsto (fun e => g e x y) u.toFilter (𝓝 r) := by
    obtain ⟨rx,hx⟩ := ha x
    obtain ⟨ry,hy⟩ := ha y
    obtain ⟨C,hC⟩ := exists_gt (rx+ry)
    let f (e) := g e x y
    have hb : ∀ᶠ e in u.toFilter, f e ∈ Icc 0 C := by
      filter_upwards [hg, (hx.add hy).eventually (ge_mem_nhds hC)] with e he hb
      have hp := raw_pseudo he.1
      let := hp.space
      exact ⟨dist_nonneg (x:=x) (y:=y), (hp.triangle x (some a) y).trans (by rwa [hp.comm x])⟩
    obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map f)
      (le_principal_iff.mpr (show Icc 0 C ∈ u.map f from hb))
    exact ⟨r, hr⟩
  choose D hD using lim
  have hlim := tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (hD x)
  exact ⟨D, isClosed_closure.mem_of_tendsto hlim (hg.mono fun _ h => subset_closure h.1),
    funext fun x => funext fun y => tendsto_nhds_unique (hD _ _) (hd' x y),
    tendsto_nhds_unique_of_eventuallyEq (hD _ _) ((hD _ _).const_mul _)
      (hg.mono fun _ h => h.2.2.1),
    tendsto_nhds_unique_of_eventuallyEq (hD _ _) ((hD _ _).const_mul _)
      (hg.mono fun _ h => h.2.2.2)⟩

def family : Family where
  good d := d ∈ closure (raw _)
  closed _ := isClosed_closure
  pull {I J} _ _ _ _ _ hd f := by
    refine MapsTo.closure (s:=raw J) (t:=raw I) (f:=fun e => e.pull f) ?_ ?_ hd
    · rintro _ ⟨K,_,v,W,p,rfl⟩
      exact ⟨K,inferInstance,v,_,p.pull f,funext fun _ => funext fun _ => p.pull_d ..⟩
    · unfold Distance.pull; fun_prop
  smul {I} _ _ _ hd s hs := by
    refine MapsTo.closure (s:=raw I) (t:=raw I) (f:=(s • ·)) ?_ ?_ hd
    · rintro _ ⟨K,_,v,W,p,rfl⟩
      obtain ⟨v',h⟩ := p.exists_powAV hs
      exact ⟨K,inferInstance,v',_,p.scalePow hs h,rfl⟩
    · fun_prop
  insert hd := insert_cl hd
  laws hd := laws hd

public theorem geometry : OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry where
  laws p := laws (subset_closure (mem_raw p))
  cat {S} _ _ _ _ p t ht a b m h z := by
    let f : Fin 4 → S := ![a,b,m,z]
    have hd : family.good ((p.pull f).d) := subset_closure (mem_raw (p.pull f))
    have he : Between ((p.pull f).d) 0 1 2 t := by
      simp only [Between,p.pull_d]
      exact h
    have := family.cat hd ht he 3
    simp only [p.pull_d] at this
    exact this
  insert_many p := p.insert_many

end OAI.NumberTheory.RankCircuits.Geo
