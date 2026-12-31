module

public import OAI.NumberTheory.Langlands.Law.Ink.InkLift
public import OAI.NumberTheory.Langlands.Law.InkAPI
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.ActionA.Orbit

/-!
# Recognition via a single Ink bench

* Detect solubility via (closure of) port values of unit-length endomorphism tuples.
* A Club singleton with reflection of solubility is realizable (under transverse conditions).
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.Law.Ink

open Filter Topology

variable {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [AllLengths A]
variable [Abel C] [Measured C] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {Y : κ → A} {k : ∀ t, Ink ι (Y t)}

theorem soluble_of_points (h : SplitsAfter A)
    (hpts : ∀ ε : ℝ, 0 < ε → ∃ v : PortVal A (Option ι),
      v.Admissible ∧ v.IsPoint ∧ ∀ t, (k t).gauge v ≤ ε) :
    Soluble (tensorBi A) k := by
  intro ε hε
  obtain ⟨v,hv,hp,hg⟩ := hpts _ (half_pos hε)
  have he : ∀ᶠ u in 𝓝 v, ∀ t, (k t).gauge u < ε :=
    eventually_all.mpr fun t => ((k t).continuous_gauge.tendsto v).eventually
      (gt_mem_nhds ((hg t).trans_lt (half_lt_self hε)))
  obtain ⟨_, ⟨X,x,hX,rfl⟩, hb⟩ :=
    ((mem_closure_iff_frequently.mp (hv.unit h hp)).and_eventually he).exists
  exact ⟨X,x,hX,fun t => (gauge_le_iff ..).mp (hb t).le⟩

theorem Soluble.of_external [Tensor C] [PortCriterion]
    (h : SplitsAfter A) {j : TFun A C} (hj : j.External)
    (hs : Soluble (tensorBi C) (fun t => (k t).map j.toAF)) :
    Soluble (tensorBi A) k := by
  apply soluble_of_points h
  intro ε hε
  obtain ⟨X,x,hX,hx⟩ := hs ε hε
  refine ⟨_, (admissible_portVal (Fmt.pointed x)).restrict' hj,
    PortVal.isPoint_port ((ActionA.regular C).restrict j) x hX, fun t => ?_⟩
  rw [gauge_restrict]
  exact (gauge_le_iff ..).mpr (hx t)

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]

theorem soluble_of_port [PortCriterion]
    (h : SplitsAfter A) {j : TFun A K} (hj : j.External)
    (S : ActionA C K)
    (p : Fmt C (Option ι)) (v : PortVal A (Option ι))
    (hv : ((p.portVal S.toBiAF).restrict j.toAF) = v)
    (hp : v.IsPoint) (hr : Reflects S.toBiAF p.tgt)
    (hg : ∀ t, (k t).gauge v ≤ 0) :
    Soluble (tensorBi A) k := by
  have hx : p.portVal (S.restrict j).toBiAF = v := hv
  have hk := (PortVal.focus_port (S.restrict j) p).symm
  rw [hx,hp.2.2] at hk
  rw [← hx] at hp
  have hi := (len_faithful C).isIso_iff.mpr ⟨hk.trans hp.1.symm, hk.trans hp.2.1.symm⟩
  apply Soluble.of_external h hj
  let x i := hi.iso.inv ≫ₐ p.arr (some i)
  apply hr _ x
  intro t
  have hx : (Fmt.pointed x).portVal S.toBiAF = p.portVal S.toBiAF := by
    symm
    apply Fmt.portVal_iso
    exact ⟨hi.iso, .refl _, by
      rintro (_ | i)
      · rfl
      · simp [x, Fmt.pointed, Ink.adjoin]⟩
  rw [← holds_of_gauge, hx, ← gauge_restrict, hv]
  exact hg t

omit [TensorMeasured A] [AllLengths A]

def points (S : ActionA C A) (ι : Type) [Fintype ι] :
    Set (PortVal A (Option ι)) :=
  closure {v | ∃ (X : C) (x : ι → Mor X X), len C X = 1 ∧
    (Fmt.pointed x).portVal S.toBiAF = v}

omit [Abel A] [Measured A] in
theorem isPoint {S : ActionA C A} {v : PortVal A (Option ι)} (h : v ∈ points S ι) :
    v.IsPoint := by
  have hc : IsClosed {w : PortVal A (Option ι) | w.IsPoint} :=
    (isClosed_eq PortVal.cont_src continuous_const).inter
      ((isClosed_eq PortVal.cont_tgt continuous_const).inter
        (isClosed_eq (PortVal.cont_rk _) continuous_const))
  refine closure_minimal ?_ hc h
  rintro w ⟨X,x,hX,rfl⟩
  exact PortVal.isPoint_port S x hX

theorem compact_points {S : ActionA C A} (h : S.IsMeasured) : IsCompact (points S ι) := by
  let box : Set (PortVal A (Option ι)) := {1} ×ˢ ({1} ×ˢ {r | ∀ q, r q ∈ Set.Icc 0 (len _ q.src)})
  have hc : IsCompact box :=
    isCompact_singleton.prod (isCompact_singleton.prod (isCompact_pi_infinite fun _ => isCompact_Icc))
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro w ⟨X,x,hX,rfl⟩
  refine ⟨hX,hX,fun q => ⟨(len _).rk_nonneg _, ((len _).rk_le_src _).trans ?_⟩⟩
  simpa [hX] using! (h.len_mul X q.src).le

omit [Fintype κ] in
theorem Soluble.point {S : ActionA C A} (h : Soluble S.toBiAF k)
    (hs : S.IsMeasured) :
    ∃ v ∈ points S ι, ∀ t, (k t).gauge v ≤ 0 := by
  let W (ε : Set.Ioi (0:ℝ)) := points S ι ∩ {v | ∀ t, (k t).gauge v ≤ ε}
  have hc ε : IsCompact (W ε) :=
    (compact_points hs).inter_right (by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le (k t).continuous_gauge continuous_const)
  have hn ε : (W ε).Nonempty := by
    obtain ⟨X,x,hX,hx⟩ := h _ ε.2
    exact ⟨_, subset_closure ⟨X,x,hX,rfl⟩, fun t => (gauge_le_iff ..).mpr (hx t)⟩
  have hm : Monotone W :=
    fun _ _ he _ hv => ⟨hv.1,fun t => (hv.2 t).trans he⟩
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    W hm.directed_ge hn hc (fun ε => (hc ε).isClosed)
  replace hv := Set.mem_iInter.mp hv
  refine ⟨v,(hv ⟨1,Set.mem_Ioi.mpr zero_lt_one⟩).1,fun t => le_of_forall_gt_imp_ge_of_dense fun ε he => ?_⟩
  exact (hv ⟨ε,he⟩).2 t

end OAI.NumberTheory.Langlands.Law.Ink

namespace OAI.NumberTheory.Langlands.Law

variable {A C : Ac.{0}} [Abel A] [Measured A] [Tensor A] [Abel C] [Measured C]
variable {ι κ : Type} [Fintype ι]

private def pad (q : Fmt A ι) :
    Option ι → Mor (bip q.src q.tgt) (bip q.src q.tgt)
  | none => 0
  | some i => bip.fst ≫ₐ q.arr i ≫ₐ bip.inr

omit [Abel A] [Measured A] [Tensor A] in
private theorem pad_eq (S : BiAF C A C) {X : C} (x : ι → Mor X X) (q : Fmt A ι) :
    (len C).rk (Ink.eval S x (pad q)) = (len C).rk (Fmt.pair S ⟨X,X,x⟩ q) := by
  have hp : Ink.eval S x (pad q) =
      (S.left X).map bip.fst ≫ₐ Fmt.pair S ⟨X,X,x⟩ q ≫ₐ (S.left X).map bip.inr := by
    rw [Ink.eval, Fintype.sum_option]
    change (S.left X).map 0 + _ = _
    rw [AF.map_zero, zero_add, Fmt.pair, Mor.sum_seq, Mor.seq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = S.map (aid X) _ ≫ₐ _ ≫ₐ S.map (aid X) _
    rw [← S.map_seq _ (aid X), ← S.map_seq, Mor.seq_aid, Mor.aid_seq]
    rfl
  rw [hp,(len C).respectsSplit.pre (i := (S.left X).map bip.inl),
    (len C).respectsSplit.post (p := (S.left X).map bip.snd)] <;>
    simp [← AF.map_seq]

variable [InkAPI] [TensorMeasured A]
variable (P : Bench A) (hc : Club (· = P)) (h : Transverse.Strong (len A))
variable (hr : Ink.ReflectsNear P.S.toBiAF)
include hc h hr

theorem Bench.press [Fintype κ] {X : P.H} (hX : len P.H X = 1)
    (x : ι → Mor X X) {Y : κ → A}
    (a : ∀ t, Option ι → Mor (Y t) (Y t))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (Z : A) (z : ι → Mor Z Z), len A Z = 1 ∧ ∀ t,
      |(len A).rk (Ink.eval (tensorBi A) z (a t)) -
       (len P.H).rk (Ink.eval P.S.toBiAF x (a t))| ≤ ε := by
  let r t := (len P.H).rk (Ink.eval P.S.toBiAF x (a t))
  have hub t : r t ≤ len A (Y t) := by
    refine ((len P.H).rk_le_src _).trans ?_
    rw [P.meas.len_mul,hX,one_mul]
  obtain ⟨s,hs,hp⟩ := InkAPI.stamps h Y r (fun _ => Length.rk_nonneg ..) hub
  let j := TFun.id A
  have hj : j.toAF.Scales 1 := AF.scales_id _
  have hk : Ink.Soluble P.S.toBiAF (fun t => (s t).ink j (a t) t) := by
    intro δ hd
    obtain ⟨Q,rfl,b,z,-,h⟩ := hp j hj a hc rfl x (fun t => by rw [hX,one_mul]) δ hd
    exact ⟨_,z,(b.scales.len_mul _).trans (by rw [hX,one_mul]),h⟩

  obtain ⟨Z,z,hZ,hz⟩ := hr _ hk _ he
  refine ⟨Z, fun i => z (.inl i), hZ, fun t => ?_⟩
  have e := InkAPI.read (hs t) hj (ActionA.regular_isMeasured A) (a t) t z
  rw [hZ,one_mul] at e
  exact e ▸ (hz t).1

open Filter Topology

theorem Bench.unit_admissible {X : P.H} (hX : len P.H X = 1) (x : ι → Mor X X) :
    (Fmt.portVal ⟨X,X,x⟩ P.S.toBiAF).Admissible := by
  let l : Filter (Finset (Fmt A ι) × Set.Ioi (0:ℝ)) := atTop ×ˢ atBot
  choose Y z hY hz using fun i : Finset (Fmt A ι) × Set.Ioi (0:ℝ) =>
    P.press hc h hr hX x (Y := fun q : i.1 => bip q.val.src q.val.tgt)
      (fun q => pad q.val) i.2.property
  suffices ht : Tendsto (fun i => Fmt.portVal ⟨Y i,Y i,z i⟩ (tensorBi A)) l
      (𝓝 (Fmt.portVal ⟨X,X,x⟩ P.S.toBiAF)) from
    PortVal.isClosed_admissible.mem_of_tendsto ht (Eventually.of_forall fun _ => admissible_portVal _)
  have hm : Tendsto (fun i => len _ (Y i)) l (𝓝 (len _ X)) :=
    tendsto_const_nhds.congr fun i => hX.trans (hY i).symm
  refine hm.prodMk_nhds (hm.prodMk_nhds (tendsto_pi_nhds.mpr fun q =>
    Metric.tendsto_nhds.mpr fun ε he => ?_))
  obtain ⟨d,hd,hde⟩ := exists_between he
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop {q}),
    tendsto_snd.eventually (eventually_le_atBot ⟨d,hd⟩)] with i hi he
  rw [Real.dist_eq]
  have hb := hz i ⟨q,hi (Finset.mem_singleton_self _)⟩
  rw [pad_eq,pad_eq] at hb
  exact hb.trans_lt ((show i.2.val ≤ d from he).trans_lt hde)

variable [AllLengths A]

theorem Bench.admissible {X : P.H} (x : ι → Mor X X) :
    (Fmt.portVal ⟨X,X,x⟩ P.S.toBiAF).Admissible := by
  rcases (len _).nonneg X |>.eq_or_lt with h0|hpos
  · have he : Fmt.portVal ⟨X,X,x⟩ P.S.toBiAF = 0 :=
      PortVal.ext h0.symm h0.symm fun q =>
        le_antisymm (((len P.H).rk_le_src _).trans
          ((P.meas.len_mul X q.src).trans (by rw [← h0,zero_mul]; rfl)).le)
          (Length.rk_nonneg ..)
    rw [he]
    let q : Fmt A ι := ⟨tUnit A,tUnit A,fun _ => 0⟩
    simpa using (admissible_portVal q).scale (r := 0) le_rfl
  obtain ⟨a,ha⟩ := AllLengths.exists_len (C := A) _ (inv_nonneg.mpr hpos.le)
  have hm : len _ ((P.S.right a) X) = 1 :=
    (P.meas.len_mul X a).trans (by rw [ha,mul_inv_cancel₀ hpos.ne'])
  have hp : (((Fmt.mk X X x).map (P.S.right a)).portVal P.S.toBiAF).Admissible :=
    P.unit_admissible hc h hr hm _
  rw [portVal_scales _ (S := P.S.toBiAF) (P.meas.right_scales a)
    ⟨fun _ _ => P.S.swap .., fun f g => P.S.swap_nat _ _ _⟩,ha] at hp
  simpa [smul_smul,hpos.ne'] using hp.scale hpos.le

theorem Bench.realizable [PortCriterion] : P.S.IsRealizable := by
  refine (PortCriterion.of_endo P.S (len _).rk (len _).respectsSplit ?_).realizable
  intro X n x
  rw [Length.rk_aid]
  exact P.admissible hc h hr x

end OAI.NumberTheory.Langlands.Law
