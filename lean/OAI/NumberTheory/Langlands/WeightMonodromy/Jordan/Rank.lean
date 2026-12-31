module

import OAI.ArithmeticGeometry.Langlands.Packing

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Song

/-!
# Comparing polynomial ranks

Normalize nonzero polynomial rows to be primitive simultaneously, by
two-place approximation. Feed matched tests on their reductions to
`MixRank` in each direction.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands

open Word Polynomial NumberField Module Submodule Filter

variable {G E K L ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Fintype ι]

variable {S : Script G E}
variable {V : Voice S K ι} {U : Voice S L ι} (hv : V.Good) (hu : U.Good)

namespace Voice

open LinearAlgebra.Langlands

variable (V)

abbrev rank (p : E[X]) := finrank K (LinearMap.range (V.op p))

abbrev RK (p : E[X]) := Fin (V.rank p)

structure Console (p : E[X]) (k coarse : ℕ) where
  P : Pivot K (V.RK p) (active V.v)
  fixed (g) : V.song p g ∈ LinearMap.range P.put
  unit (g) : ‖V.song p g‖ = 1
  seed : V.RK p → G
  basis : ApproxBasis (P.take ∘ V.song p ∘ seed) k
  close {g h} : S.near coarse g h → ‖V.song p g - V.song p h‖ ≤ grain K (k+1)

variable {V} {p : E[X]}

include hv in
theorem Good.console (unit : ∀ g, ‖V.song p g‖ = 1) :
    ∀ᶠ k in atTop, ∀ᶠ coarse in atTop, Nonempty (V.Console p k coarse) := by
  obtain ⟨P,hP⟩ := Pivot.for_space (LinearMap.range (V.op p))
  have span : Submodule.span K (Set.range (V.song p)) = LinearMap.range P.put := by
    change Submodule.span K (Set.range (V.op p ∘ V.wind.row)) = _
    rw [Set.range_comp, ← map_span, V.wind.span_row, ← LinearMap.range_eq_map, hP]
  obtain ⟨seed,k₀,hk⟩ := prescribe (P.span_take span)
    (fun g ↦ (P.norm_take _).trans (unit g).le)
  let c := ‖fun i ↦ V.op p (Pi.basisFun K _ i)‖
  have op := norm_map_le_mul_of_basisFun (C:=c) (V.op p) (norm_nonneg _) (fun i ↦ norm_le_pi_norm
    (fun i ↦ V.op p (Pi.basisFun K _ i)) i)
  filter_upwards [eventually_ge_atTop k₀] with k le
  have tend : Tendsto (fun n ↦ c * grain K n) atTop (nhds 0) := by
    simpa [grain] using (tendsto_pow_atTop_atTop_of_one_lt (resChar_real_gt K)).inv_tendsto_atTop.const_mul c
  have pos : 0 < grain K (k+1) := by
    have := resChar_real_gt K
    unfold grain; positivity
  filter_upwards [tend.eventually (gt_mem_nhds pos)] with d tiny
  refine ⟨⟨P,fun g ↦ span ▸ subset_span ⟨g,rfl⟩,unit,seed,hk.mono le,?_⟩⟩
  intro g h s
  rw [song,song,← map_sub]
  exact (op _).trans ((mul_le_mul_of_nonneg_left (hv.wind_close s) (norm_nonneg _)).trans tiny.le)

namespace Console

variable {k coarse t : ℕ} (F : V.Console p k coarse)

def coords (t : ℕ) : (ι → Word K t) →ₗ[Word K t] (V.RK p → Word K t) :=
  (F.P.coords t).comp (cut _)

theorem onto : Function.Surjective (F.coords t) :=
  (F.P.onto _).comp (fun x ↦ ⟨_, cut_pad _ x⟩)

theorem eval (g) (w) :
    V.note p t g ⬝ᵥ w = redVec _ (F.P.take (V.song p g)) ⬝ᵥ F.coords t w := by
  rw [note, pad_dot, F.P.eval_take (F.unit g).le (F.fixed g)]
  rfl

theorem fits {g h} (s : S.near coarse g h) :
    Fits k (F.P.take (V.song p h)) (redVec t (F.P.take (V.song p g))) := by
  refine ⟨_, redVec_self ((F.P.norm_take _).trans (F.unit _).le),?_⟩
  rw [← map_sub]
  exact (F.P.norm_take _).trans (F.close s)

end Console
end Voice

namespace Duet

variable {p : E[X]}

include hv hu

theorem request {n t s k coarse fine m : ℕ} (whole : Whole (C (m : E) * p))
    (ft : t ≤ fine) (fs : s ≤ fine)
    (small : slim n * S.loss p.natDegree * volume (C (m:E)*p) ≤ 1)
    (F : V.Console p k coarse) (H : U.Console p k coarse)
    {b : Board} {Q : Show G b} (play : Q.Plays S n p.natDegree coarse fine (slim n))
    (seed : ι → G) :
    Nonempty (Mix.RankRequest V.c U.c V.v U.v n k m
      ((mixed V U t s).calls Q seed (V.c.base ^ t)) (V.RK p) (U.RK p) (Fin (p.natDegree+1))) := by
  refine ⟨{
    fam := fun i ↦ play.begin (some (F.seed i))
    row := fun _ o ↦ zip (V.note p t (Q.pick o)) (U.note p s (Q.pick o))
    active := ?_
    primitive := fun _ _ ↦ zip_primitive (primitive_pad (primitive_red (F.unit _)))
      (primitive_pad (primitive_red (H.unit _)))
    lifts := ?_
    coords := F.coords t
    coords' := H.coords s
    surjective := F.onto
    surjective' := H.onto
    first := ⟨_,F.basis,?_⟩
    second := fun _ _ ↦ ⟨_, H.eval _⟩
  }⟩
  · intro i o
    change zip (mask V.v * V.note p t _) (mask U.v * U.note p s _) = zip 0 0
    exact congrArg₂ zip (mask_pad _ _) (mask_pad _ _)
  · intro i o x hx
    have pos := pow_nonneg V.c.base_pos.le t
    obtain ⟨w,bd,hv',hu'⟩ := lifts hv hu play pos (slim_pos n).le ft fs (Q.pick_spec o) hx
    have le := natDegree_C_mul_le (m : E) p
    refine ⟨whole.melody w, ?_, (whole.bound bd le).trans ?_⟩
    · rw [zip_dot]
      have e := hv'.note hv whole le
      have d := hu'.note hu whole le
      rw [Voice.note_nat_mul _ _ _ _ (F.unit _).le, smul_dotProduct] at e
      rw [Voice.note_nat_mul _ _ _ _ (H.unit _).le, smul_dotProduct] at d
      exact Prod.ext e d
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (small.trans (show 1 ≤ Calls.slack n from Real.one_le_exp (Real.sqrt_nonneg _))) pos
  · intro i o
    obtain ⟨x,-,hx⟩ := Q.pick_spec o
    exact ⟨_, F.fits (play.slot_close hx), F.eval _⟩

open Dial

theorem rank_le [Nonempty ι] {perm : Permit} (live : S.Live perm) (ext : MixRank perm)
    (unit : ∀ g, ‖V.song p g‖ = 1) (unit' : ∀ g, ‖U.song p g‖ = 1) :
    V.rank p ≤ U.rank p := by
  obtain ⟨m,hm,whole⟩ := clear_one p
  obtain ⟨k₀,hk⟩ := eventually_atTop.mp ((hv.console unit).and (hu.console unit'))
  obtain ⟨d,k,le,⟨A⟩⟩ := casting hv hu k₀
  obtain ⟨coarse,cost,⟨F⟩,⟨H⟩⟩ :=
    ((eventually_ge_atTop (k+1)).and ((hk k le).1.and (hk k le).2)).exists
  obtain ⟨C,hC⟩ := pair V.c U.c
  have event := ext V.c U.c V.v U.v k d C (V.RK p) (U.RK p) (Fin (p.natDegree+1)) m hm
  let M := S.loss p.natDegree * volume (Polynomial.C (m:E) * p)
  obtain ⟨n,extract,hl,lt,ls,hn⟩ :=
    (event.and ((live p.natDegree coarse C).and
      ((Dial.eventually_ge V.c zero_lt_one k).and
        ((Dial.eventually_ge U.c zero_lt_one k).and (eventually_ge_atTop ⌈M⌉₊))))).exists
  obtain ⟨a,b,link,ok,Q,play⟩ := hl
  obtain ⟨ft,fs,h1,h2,h3⟩ := hC n
  have small : slim n * M ≤ 1 := by
    rw [slim, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.mp hn).trans (by simp)
  obtain ⟨req⟩ := request hv hu whole ft fs (by rw [mul_assoc]; exact small) F H play A.seed
  simpa only [Voice.RK, Fintype.card_fin] using extract ft fs h1 h2 h3 ok _
    (A.mix hv hu play lt ls ft fs cost (slim_le n)) req

omit hu in
private theorem aim (hp : Whole p) (hn : V.op p ≠ 0) :
    ∃ t, ∃ y : Word K t, ∀ a : 𝓞 E, V.c.red t a = y →
      (a : E) ≠ 0 ∧ ∀ g, ‖V.song (C (a:E)⁻¹ * p) g‖ = 1 := by
  have pos : 0 < ‖V.song p 1‖ := norm_pos_iff.mpr (V.wind.aeval_ne hn _)
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one pos (inv_lt_one_of_one_lt₀ (resChar_real_gt K))
  rw [inv_pow] at ht
  obtain ⟨i,hi⟩ := not_forall.mp (mt (pi_norm_lt_iff pos).mpr (lt_irrefl ‖V.song p 1‖))
  let x := V.song p 1 i
  have e : ‖x‖ = ‖V.song p 1‖ := (norm_le_pi_norm ..).antisymm (not_lt.mp hi)
  refine ⟨t,red t x, fun a ha ↦ ?_⟩
  have lt := (((codec_red _ _).eq_iff (red_self (e.trans_le (hv.song_bd hp _)))).mp ha).trans_lt ht
  have norm : ‖V.c.emb a‖ = ‖V.song p 1‖ := by
    rw [sub_eq_add_neg] at lt
    simpa [e] using (IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := V.c.emb a) (y := -x)
      (lt.trans_le (by rw [norm_neg,e]; exact le_max_right ..)))
  refine ⟨fun eq ↦ pos.ne (by simpa [eq] using norm), fun g ↦ ?_⟩
  rw [Voice.song_C_mul, norm_smul, map_inv₀, norm_inv, norm,
    show ‖V.song p g‖ = _ from hv.shifts.eval_norm _ g 1]
  exact inv_mul_cancel₀ pos.ne'

omit hv hu in
private theorem rank_C_mul {a : E} (ha : a ≠ 0) :
    V.rank (C a * p) = V.rank p := by
  rw [Voice.rank, Voice.rank, Voice.op_C_mul, LinearMap.range_smul _ _ (by simpa)]

theorem rank [Nonempty ι] {perm : Permit} (live : S.Live perm)
    (ex : MixExtraction perm) (ext : MixRank perm)
    (ne : ∃ x, ‖V.c.emb x‖ ≠ ‖U.c.emb x‖) (p : E[X]) :
    V.rank p = U.rank p := by
  obtain ⟨f,hf,hf'⟩ := Duet.minpoly hv hu live ex ne
  obtain ⟨m,hm,hp⟩ := clear_one p
  have nz : (m:E) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← rank_C_mul (V:=V) nz, ← rank_C_mul (V:=U) nz]
  let q := C (m:E) * p
  have eq : V.op q = 0 ↔ U.op q = 0 := by
    rw [Voice.op, Voice.op, ← minpoly.dvd_iff, ← minpoly.dvd_iff]
    change V.wind.mu ∣ _ ↔ U.wind.mu ∣ _
    rw [← hf, ← hf', map_dvd_map', map_dvd_map']
  by_cases z : V.op q = 0
  · rw [Voice.rank,Voice.rank,z,eq.mp z]
    rw [LinearMap.range_zero, LinearMap.range_zero]
    simp
  obtain ⟨t,x,hx⟩ := aim hv hp z
  obtain ⟨s,y,hy⟩ := aim hu hp (mt eq.mpr z)
  obtain ⟨a,ha⟩ := V.c.prod_surjective U.c ne t s (x,y)
  obtain ⟨nz',unit⟩ := hx a (congrArg Prod.fst ha)
  obtain ⟨-,unit'⟩ := hy a (congrArg Prod.snd ha)
  rw [← rank_C_mul (V:=V) (inv_ne_zero nz'), ← rank_C_mul (V:=U) (inv_ne_zero nz')]
  exact le_antisymm (rank_le hv hu live ext unit unit') (rank_le hu hv live ext unit' unit)

end Duet
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
