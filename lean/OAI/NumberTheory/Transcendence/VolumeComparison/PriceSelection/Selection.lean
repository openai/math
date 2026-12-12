module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PhaseCompatibility
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SeriesInterpolation
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PriceSlice
public import OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm.Mark
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.CompressedPowers

/-!
# PriceSelection assembly steps

Not TR. Listen (either place) and Paint (p).
Includes generic phase compatibility (cf. OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H.Proof tower)
and the literal ModelSequence slice of any Warm price.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

section

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice PeriodBounds

/-! ## Projection -/

private lemma trim (f : ℕ → Ultrafilter ℕ) {n m : ℕ} (h : n ≤ m)
    (P : (Fin n → ℕ) → Prop) :
    (∀ᶠ a : Fin m → ℕ in cascade f m, P (fun i => a (i.castLE h))) ↔
    ∀ᶠ a in cascade f n, P a := by
  induction h with
  | refl => exact Iff.rfl
  | @step m h ih =>
    change (∀ᶠ a : Fin m → ℕ in cascade f m, ∀ᶠ b in f m,
      P (fun i => Fin.snoc (α := fun _ => ℕ) a b ((i.castLE h).castSucc))) ↔ _
    simpa only [Fin.snoc_castSucc, eventually_const] using ih

private lemma thinning (f F : ℕ → Ultrafilter ℕ) {n m : ℕ}
    (e : Fin n → Fin m) (he : StrictMono e) (h : ∀ i : Fin n, f i = F (e i))
    (P : (Fin n → ℕ) → Prop) :
    (∀ᶠ a in cascade F m, P (a ∘ e)) ↔
    ∀ᶠ b in cascade f n, P b := by
  induction n generalizing m with
  | zero =>
    simp_rw [show ∀ a : Fin m → ℕ, a ∘ e = Fin.elim0 from fun _ => Subsingleton.elim ..,
      eventually_const]
    exact Iff.rfl
  | succ n ih =>
    let k := (e (Fin.last n)).val
    let prior (i : Fin n) : Fin k :=
      ⟨_, he i.castSucc_lt_last⟩
    let e' (i : Fin (n+1)) : Fin (k+1) :=
      ⟨_, Nat.lt_add_one_iff.mpr (he.monotone (Fin.le_last i))⟩
    refine (trim F (m := m) (show k+1 ≤ m from Fin.isLt _) (fun a => P (a ∘ e'))).trans ?_
    have eq (a : Fin k → ℕ) (b) :
        Fin.snoc a b ∘ e' = Fin.snoc (a ∘ prior) b := by
      funext i
      cases i using Fin.lastCases with
      | last =>
        change Fin.snoc (α := fun _ => ℕ) a b (Fin.last k) = _
        simp
      | cast i =>
        change Fin.snoc (α := fun _ => ℕ) a b (prior i).castSucc = _
        simp
    change (∀ᶠ a in cascade F k, ∀ᶠ b in F k, P (Fin.snoc a b ∘ e')) ↔ _
    have last : F k = f n := (h (Fin.last n)).symm
    simp_rw [eq, last]
    exact ih prior (fun _ _ hij => he hij) (fun i => h i.castSucc)
      (fun a => ∀ᶠ b in f n, P (Fin.snoc a b))

private lemma extractSlot {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] (g : Fountain p)
    {n : ℕ} (e : Fin n → ℕ) (he : StrictMono e)
    (f : ℕ → Ultrafilter ℕ) (h : ∀ i : Fin n, f i = g.marg (e i)) :
    g.ultra.map (fun a i => g.slot (e i) a) = cascade f n := by
  obtain ⟨m,hm⟩ := Finite.exists_le e
  let toPrefix i : Fin (m+1) := ⟨e i, Nat.lt_add_one_iff.mpr (hm i)⟩
  refine Ultrafilter.ext fun P => Iff.trans ?_
    (thinning f g.marg toPrefix he h P)
  rw [← g.fubini]
  exact Iff.rfl

/-! ## Countable master -/

private lemma master (f : ℕ → Ultrafilter ℕ) :
    ∃ (u : Ultrafilter ℕ) (slot : ℕ → ℕ → ℕ), (u : Filter ℕ) ≤ cofinite ∧
      ∀ n : ℕ, u.map (fun a (i : Fin n) => slot i a) = cascade f n := by
  choose enc inj using fun n => Countable.exists_injective_nat (Fin n → ℕ)
  let decode (i n b : ℕ) :=
    if hi : i < n then Function.invFun (enc n) b ⟨i,hi⟩ else 0
  let slot i (k : ℕ) := decode i k.unpair.1 k.unpair.2
  let code n a := Nat.pair n (enc n a)
  let base : Ultrafilter ℕ := Ultrafilter.of atTop
  have grows (r) : ∀ᶠ m : ℕ in base, r ≤ m :=
    (eventually_ge_atTop r).filter_mono (Ultrafilter.of_le _)
  refine ⟨base.bind (fun n => (cascade f n).map (code n)), slot, ?_, fun n => ?_⟩
  · rw [Nat.cofinite_eq_atTop]
    intro A h
    obtain ⟨r,hr⟩ := mem_atTop_sets.mp h
    change ∀ᶠ m : ℕ in base, ∀ᶠ a in cascade f m, code m a ∈ A
    exact (grows r).mono fun _ hm => .of_forall fun _ => hr _ (hm.trans (Nat.left_le_pair ..))
  · apply Ultrafilter.ext
    intro A
    change (∀ᶠ m : ℕ in base, ∀ᶠ a in cascade f m,
      (fun i : Fin n => slot i (code m a)) ∈ A) ↔ _
    refine (eventually_congr ?_).trans eventually_const
    filter_upwards [grows n] with m hm
    have addr (a : Fin m → ℕ) (i : Fin n) : slot i (code m a) = a (i.castLE hm) := by
      unfold slot code
      rw [Nat.unpair_pair]
      unfold decode
      rw [dite_eq_left (i.isLt.trans_le hm)]
      exact congrFun (Function.leftInverse_invFun (inj m) a) (i.castLE hm)
    simp_rw [addr]
    exact trim f hm A

public theorem Wellspring.of_prerequisites [SamplingBound] : Wellspring where
  spur := Spur_nonempty
  lift {p} _ s := by
    obtain ⟨u,slot,hu,h⟩ := master (fun i => (s i).marg)
    obtain ⟨_, D⟩ := SamplingBound.deluge p u hu
    obtain ⟨D⟩ := D
    choose phase hp using fun i => D.of_bounded (x := (s i).seq ∘ slot i)
      ⟨1, .of_forall fun _ => ((s i).unit _).le⟩
    exact ⟨inferInstance, {
      ultra := u
      deluge := D
      phase := phase
      norm := fun i => tendsto_nhds_unique (D.norm' (hp i)) (by simp [Spur.unit])
      seq := fun i => (s i).seq
      unit := fun i => (s i).unit
      distinct := fun i => (s i).distinct
      slot := slot
      carries := hp
      marg := fun i => (s i).marg
      marg_free := fun i => (s i).free
      fubini := h
    }, rfl⟩

/-! ## Passing to a coarser mesh -/

private lemma patch (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ cofinite)
    (A : Set ℕ) (h : ∀ᶠ i in u, i ∈ A) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ ∀ᶠ i in u, f i = i := by
  classical
  have big : A.Infinite := by
    intro small
    have h' : ∀ᶠ i in u, i ∉ A := hu (show Aᶜ ∈ cofinite by simpa)
    obtain ⟨_,a,b⟩ := (h.and h').exists
    exact b a
  -- Find an infinite spare set
  let g (k i : ℕ) := (Set.Infinite.natEmbedding A big (Nat.pair k i)).val
  have inj {k i l j} (e : g k i = g l j) : k = l ∧ i = j := by
    have eq := (Set.Infinite.natEmbedding A big).injective (Subtype.val_injective e)
    simpa using congrArg Nat.unpair eq
  obtain ⟨k,hk⟩ : ∃ k, ∀ᶠ i in u, i ∉ Set.range (g k) := by
    by_contra! all
    obtain ⟨_, ⟨i,rfl⟩, ⟨j,e⟩⟩ := ((all 0).and (all 1)).exists
    exact one_ne_zero (inj e).1
  let keep := A \ Set.range (g k)
  refine ⟨fun i => if i ∈ keep then i else g k i, fun {i j} e => ?_, fun i => ?_,
    (h.and hk).mono (fun _ hi => ite_eq_left hi)⟩
  · dsimp only at e
    split_ifs at e with a b b
    · exact e
    · exact (a.2 ⟨_,e.symm⟩).elim
    · exact (b.2 ⟨_,e⟩).elim
    · exact (inj e).2
  · dsimp only
    split
    · exact (show i ∈ keep from ‹_›).1
    · exact Subtype.prop _

private lemma zoom {p : ℕ} [Fact p.Prime] (s : Spur p) (n : ℕ+) :
    ∃ t : Spur p, t.marg = s.marg ∧ ∀ᶠ i in t.marg, t.seq i = s.seq i ^ n.val := by
  obtain ⟨C,_,color,⟨c,hc⟩,sep⟩ := s.swatch n
  obtain ⟨f,inj,h,hf⟩ := patch s.marg s.free {i | color i = c} hc
  let t : Spur p :=
    ⟨fun i => s.seq (f i) ^ n.val, by simp [s.unit],
     fun i j hij => sep (inj.ne hij) (Eq.trans (h i) (h j).symm),
     s.marg, s.free⟩
  exact ⟨t, rfl, hf.mono fun _ hi => by simp [t,hi]⟩

private lemma along {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] (g : Fountain p) (i : ℕ)
    {P : ℕ → Prop} (h : ∀ᶠ b in g.marg i, P b) : ∀ᶠ a in g.ultra, P (g.slot i a) := by
  let slot (a) (j : Fin 1) := g.slot i a
  change ∀ᶠ b : Fin 1 → ℕ in g.ultra.map slot, P (b (Fin.last 0))
  have eq : g.ultra.map slot = cascade (fun _ => g.marg i) 1 :=
    extractSlot g (fun _ => i) (fun _ _ e => (e.ne (Subsingleton.elim ..)).elim)
      _ (fun _ => rfl)
  rw [eq]
  change ∀ᶠ b : ℕ in g.marg i, P (Fin.snoc (α := fun _ => ℕ) Fin.elim0 b (Fin.last 0))
  simpa only [Fin.snoc_last] using h

private lemma raises {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] (g : Fountain p) (i n : ℕ) :
    g.deluge.R (g.phase i ^ n) (fun a => g.seq i (g.slot i a) ^ n) := by
  -- As GaussNorm.Flow power
  induction n with
  | zero => simp only [pow_zero]; exact g.deluge.one
  | succ n ih => simp only [pow_succ]; exact g.deluge.mul ih (g.carries i)

public theorem facsimile : Facsimile where
  pop f n V K hK h x t := by
    have one (a : Fin n → ℕ) : ∃ y ∈ K, Tendsto (fun b => V (Fin.snoc a b)) (f n) (𝓝 y) :=
      hK.ultrafilter_le_nhds ((f n).map fun b => V (Fin.snoc a b))
        (le_principal_iff.mpr (show ∀ᶠ b in f n, V (Fin.snoc a b) ∈ K from
          .of_forall fun _ => h _))
    choose W hW tW using one
    refine ⟨W, ?_, hW, tW⟩
    intro S hS
    obtain ⟨D,hD,Dclosed,dS⟩ := exists_mem_nhds_isClosed_subset hS
    have last : ∀ᶠ a in cascade f n, ∀ᶠ b in f n, V (Fin.snoc a b) ∈ D := t.eventually hD
    exact last.mono fun a ha => dS (Dclosed.mem_of_tendsto (tW a) ha)
  endgame _ := rfl
  select := extractSlot
  colors := Spur.swatch
  project g i n := by
    obtain ⟨s,e,t⟩ := zoom (g.spur i) n
    have he : ∀ᶠ a in g.ultra, s.seq (g.slot i a) = g.seq i (g.slot i a) ^ n.val :=
      along g i (by rw [e] at t; exact t)
    refine ⟨s,e,t,he, g.deluge.congr (raises g i _) ?_⟩
    refine tendsto_const_nhds.congr' (he.mono fun a ha => ?_)
    simp [ha]
  multiple d := by
    refine ⟨∏ e ∈ d, e, fun e he => ?_⟩
    obtain ⟨n,hn⟩ := Finset.dvd_prod_of_mem (fun a => a) he
    exact ⟨n, congrArg _ hn⟩

end

open Puiseux Tensor PeriodBounds ExactCosts Arith Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

attribute [local instance] Arith.primes_fact

variable {J X K : Type} [Fintype J] [Fintype X] [Nonempty X] [Field K]
    {v : RPlace} {t : ℝ} (P : Warm v t) (L : Layout Plane X)

/-- Literal ModelSequence slice on any layout. One sum penalty works even as the power varies. -/
private lemma inked :
    ∃ f : ModelSequence (completedAt v) X, f.t = t ∧ f.fee = P.ρ L ∧
      f.cost = (fun l => P.ρ (L.pow l)) ∧ f.loss = inkLossAux L v t := by
  classical
  let s := insert (0 : Plane) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL (l) : (L.pow l).supp ⊆ s :=
    (L.supp_pow l).trans (by simp [s])
  have hw := OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_nonneg s
  cases v with
  | none =>
    exact ⟨{
      fee := P.ρ L
      cost := fun l => P.ρ (L.pow l)
      t := t
      t_pos := Thermal.tpos P
      c := Flat.width s + t
      c_nn := add_nonneg hw (Thermal.tpos P).le
      positive := fun _ => P.pos _
      zero := fun _ => P.zero _
      scale := fun _ _ _ => Thermal.smul ..
      power := fun _ _ => Thermal.pow ..
      batch := fun l _ _ _ _ _ h => Thermal.sum_le P hs (hL l) h
    }, rfl, rfl, rfl, rfl⟩
  | some p =>
    exact ⟨{
      fee := P.ρ L
      cost := fun l => P.ρ (L.pow l)
      t := t
      t_pos := OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.tpos P
      c := Flat.width s
      c_nn := hw
      positive := fun _ => P.pos _
      zero := fun _ => P.zero _
      scale := fun _ _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.smul ..
      power := fun _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.pow ..
      batch := fun l _ _ _ _ _ h => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.sum_le P hs (hL l) h
    }, rfl, rfl, rfl, by simp only [ModelSequence.loss, inkLossAux, reduceCtorEq, ↓reduceIte, add_zero, s]⟩

public lemma film_of_warm :
    ∃ f : ModelSequence (completedAt v) X, f.t = t ∧ f.fee = P.ρ L ∧
      f.cost = fun l => P.ρ (L.pow l) := by
  obtain ⟨f,a,b,c,-⟩ := inked P L
  exact ⟨f,a,b,c⟩

public theorem Listen.of_prerequisites : Listen where
  sharp := by
    intro J K X _ _ _ _ v t P L σ F z hz hF M h l i
    obtain ⟨f, ht, hf, hc, hi⟩ := inked P L
    have hv : Sees (torus J (completedAt v)) := by
      cases v
      · exact eyes_arch
      · exact eyes_finite
    intro c hc0
    have nz : mon z i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (hz _)
    have nc : σ ∘ c ≠ 0 := fun eq => hc0 (funext fun x => (map_eq_zero σ).mp (congrFun eq x))
    have cg : (fun g => term σ z g i) ∘ tpow F l = mon z i • (σ ∘ c) :=
      funext fun _ => mul_comm ..
    have pay := f.pay hF hv (Real.exp_pos M).le
      (fun u hu => by rw [hf]; exact h u hu)
      (.inl ⟨i,rfl⟩) l
    rw [cg, f.scale, ht, hc] at pay
    have a := Real.rpow_pos_of_pos (norm_pos_iff.mpr nz) t
    have b := P.pos (L.pow l) nc
    have bill := Real.log_le_log (mul_pos a b) pay
    rw [Real.log_mul a.ne' b.ne', Real.log_rpow (norm_pos_iff.mpr nz),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_pow, Real.log_exp] at bill
    rw [add_comm]
    rw [← hi]
    exact bill.trans_eq (add_comm ..)

public theorem priceSelection_holds : GaussNorm.Paint := by
  intro p _ _ g J _ slot inj _ P X _ _ L N c m s F z hz r h
  let G (x : X) : Puiseux J ℂ_[p] := ∑ i ∈ s, HahnSeries.single (m i) (c i x)
  have ha (x) : Absolute (.id _) 1 (G x) :=
    (absoluteRing (.id _) 1).sum_mem fun _ _ => absolute_single _ fun _ e =>
      (one_ne_zero e).elim
  have he (u) (hu : ∀ j, ‖u j‖ = 1) : sample G u = F u := by
    funext x
    unfold sample G
    rw [eval_sum]
    · simp [eval_single, F]
    · exact fun _ _ => absolute_single _ fun j e => by exfalso; simpa [e] using hu j
  let := Fintype.ofFinite X
  obtain ⟨f, _, hf, _⟩ := film_of_warm (v := some ⟨p,Fact.out⟩) P L
  change f.fee = P.ρ L at hf
  rw [← hf, ← he z hz]
  obtain ⟨b,hb⟩ := Finite.exists_le slot
  let sling : J ↪ Fin (b+1) :=
    ⟨fun j => ⟨slot j,Nat.lt_add_one_of_le (hb j)⟩, fun _ _ e => inj (congrArg Fin.val e)⟩
  apply ModelSequence.rebound g.spur sling (fun _ => 1) 1 (fun _ => norm_one) ha f r _ z hz
  have eq : spurUF g.spur (b+1) = _ := (g.fubini (b+1)).symm
  rw [eq, Ultrafilter.coe_map, eventually_map]
  filter_upwards [h] with a ha'
  simp only [PNat.one_coe, pow_one, Pi.one_apply, one_mul]
  rw [he, hf]
  · exact ha'
  · exact fun _ => g.unit ..

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
