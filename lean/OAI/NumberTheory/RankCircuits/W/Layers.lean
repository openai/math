module

public import OAI.NumberTheory.RankCircuits.W.Tint
public import OAI.NumberTheory.RankCircuits.W.Tag
public import OAI.NumberTheory.RankCircuits.Sharp.Layers

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tint

open W NumberField

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

section
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

local notation "T" => Over K (W p A)
local notation "R" => (Over.map reduce (K:=K) (R:=W p A))

def layer (ϖ : 𝓞 K) (n : ℕ) : Ideal T :=
  (Ideal.span {Over.ofR _ ϖ ^ n}).comap R

variable {ϖ : 𝓞 K}

omit [IsGalois ℚ K] in
section

omit [NumberField K] in
lemma mem_layer (n : ℕ) (x : T) : x ∈ layer ϖ n ↔ Over.ofR _ ϖ ^ n ∣ R x :=
  Ideal.mem_span_singleton

lemma surj_over : Function.Surjective R := by
  let b := RingOfIntegers.basis K
  intro y
  choose a ha using fun i => reduce_surj (Over.coord b i y)
  obtain ⟨x,e⟩ := Over.surj b a
  exact ⟨x,Over.ext b fun i => by rw [Over.coord_map,e,ha]⟩


lemma zero_coords (x : T) :
    R x = 0 ↔ ∀ i k, Over.coord (RingOfIntegers.basis K) i x ∈ hush k := by
  simp_rw [← reduce_zero, ← Over.coord_map]
  constructor
  · intro h; simp [h]
  · intro h; exact Over.ext (RingOfIntegers.basis K) (fun i => by simp [h])

omit [NumberField K] in
lemma layer_mul (m n : ℕ) :
    (layer ϖ m : Ideal T) * layer ϖ n ≤ layer ϖ (m+n) := by
  rw [Ideal.mul_le]
  simp only [mem_layer,map_mul,pow_add]
  exact fun _ h _ g => mul_dvd_mul h g

end

namespace Uniform
variable (h : Uniform p ϖ)
include h

lemma level (x : T) (k : ℕ) :
    x ∈ layer ϖ (k*padE K p) ↔
      ∀ i, Over.coord (RingOfIntegers.basis K) i x ∈ hush k := by
  rw [mem_layer,Nat.mul_comm,pow_mul]
  trans (p.val:Over K (Q p A)) ^ k ∣ R x
  · exact ⟨dvd_trans (pow_dvd_pow_of_dvd h.p_dvd_pow _),
        dvd_trans (pow_dvd_pow_of_dvd h.pow_dvd_p _)⟩
  rw [← map_natCast (Over.ofL K),← map_pow,Over.ofL_dvd (RingOfIntegers.basis K)]
  simp only [Over.coord_map,reduce_dvd]

lemma all_layer (x : T) : (∀ n, x ∈ layer ϖ n) ↔ R x = 0 := by
  constructor
  · intro g; exact (zero_coords x).mpr fun i k => (h.level x k).mp (g _) i
  · intro g; simp [mem_layer,g]


lemma saturated (x : T) (n : ℕ) (hn : 0 < n) :
    (∀ i, (n:T)*x ∈ layer ϖ i) → ∀ i, x ∈ layer ϖ i := by
  rw [h.all_layer,h.all_layer,map_mul,map_natCast]
  intro g
  exact (regular_nat_over n hn).left (by simpa)

end Uniform
end

open Spectrum

variable {S : Scene} {α : Type} {ϖ : 𝓞 K}

omit [IsGalois ℚ K] in
lemma stable (M : Model S (Cp p)) (n) (F : Frame S) (U)
    (x : Over K (W p M.A)) (hx : x ∈ layer ϖ n) :
    M.oe F U x ∈ layer ϖ n := by
  rw [mem_layer] at *
  obtain ⟨y,e⟩ := hx
  obtain ⟨z,rfl⟩ := surj_over y
  have d : Over.map reduce (x - Over.ofR _ (ϖ ^ n) * z) = 0 := by simp [e]
  have g : Over.map reduce (M.oe F U (x - Over.ofR _ (ϖ ^ n) * z)) = 0 := by
    rw [zero_coords] at d ⊢
    intro i k
    rw [Model.coord_oe]
    exact Model.e_hush F U (d i k)
  rw [map_sub,M.oe_ofR_mul,map_sub,sub_eq_zero,map_mul,Over.map_ofR,map_pow] at g
  exact ⟨_,g⟩

variable [Finite α]


variable {w : World S p α}

lemma quiet_pi (hw : w.Forward) {I : Type} {σ : I → Type} (f : α → ∀ i, σ i)
    (h : ∀ i, w.Quiet (fun a => f a i)) : w.Quiet f := by
  classical
  apply World.quiet_of_separation hw
  intro a b hne
  obtain ⟨i,e⟩ := Function.ne_iff.mp hne
  exact ⟨_,h i (fun x => if x = f a i then 1 else 0) 1,by simp [Ne.symm e]⟩

namespace Uniform

local notation "b" => RingOfIntegers.basis K

lemma decode (h : Uniform p ϖ) (hw : w.Forward) (k : ℕ) (f : α → 𝓞 K)
    (hf : ∀ F U, IsCell U → PosBand U →
      w.M.oe F U (w.signal f) ∈ layer ϖ (k * padE K p))
    (hd : ∀ a r, (p.val:𝓞 K)^k ∣ f a - f r → f a = f r) :
    w.Quiet f := by
  apply World.quiet_residue_tuple hw (fun i a => (b).repr (f a) i) (fun _ => k)
  · intro i
    refine World.quiet_iff_hush.mpr (fun F U hu hb => ?_)
    have e := (h.level _ _).mp (hf F U hu hb) i
    rw [Model.coord_oe,World.coord_signal] at e
    exact e
  · intro a r he
    symm
    apply hd
    rw [← (b).sum_repr (_ - _)]
    apply Finset.dvd_sum
    intro i _
    rw [zsmul_eq_mul]
    apply dvd_mul_of_dvd_left
    rw [map_sub,Finsupp.sub_apply]
    simpa using map_dvd (Int.castRingHom (𝓞 K)) (Int.modEq_iff_dvd.mp (he i))


lemma silence (h : Uniform p ϖ) (hw : w.Forward) (f : α → 𝓞 K) :
    (∀ n F U, IsCell U → PosBand U → w.M.oe F U (w.signal f) ∈ layer ϖ n) ↔
      w.Quiet f := by
  constructor
  · intro hf
    apply World.quiet_residue_tuple hw (fun ik : _ × ℕ => fun a => (b).repr (f a) ik.1) Prod.snd
    · rintro ⟨i,k⟩
      refine World.quiet_iff_hush.mpr (fun F U hu hb => ?_)
      have e := (h.level _ k).mp (hf _ F U hu hb) i
      rw [Model.coord_oe,World.coord_signal] at e
      exact e
    · intro a r he
      apply (b).ext_elem
      intro i
      let z := (b).repr (f r) i - (b).repr (f a) i
      obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt z.natAbs p.prop.one_lt
      have hz : p.val ^ n ∣ z.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (he (i,n)))
      by_contra ne
      exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))) hz)
  · intro hf n F U hu hb
    refine (h.all_layer _).mpr ((zero_coords _).mpr (fun i k => ?_)) n
    rw [Model.coord_oe,World.coord_signal]
    exact World.quiet_iff_hush.mp (hf (fun x => ((b).repr x i : Ainf p)) k) F U hu hb

end Uniform


open Set
open scoped Pointwise

omit [Finite α] in
lemma hush_shell (g : α → Ainf p) (hg : ∀ i a, phi i (g a) = g a)
    (k : ℕ) (b : Band) (hb : (p.val:ℝ) * b.a ≤ b.b)
    (h : ∀ F : Frame S, w.proj F (F.slab b) g ∈ hush k) :
    w.QuietThrough g k := by
  rw [World.quiet_iff_hush]
  intro F U hu hp
  change w.M.wact.e F U (w.x.wval g) ∈ hush k
  apply w.M.wact.shell_glue b.pos (q_gt p) hu hp _ (· ∈ hush k) (fun _ _ => add_mem)
  intro V hv _ j sh
  have t := Model.scale_pos p j
  have sv : V ⊆ ((p.val:ℝ)^j) • F.slab b := by
    intro q hq
    obtain ⟨r,rfl⟩ : ∃ r, ((p.val:ℝ)^j) • r = q :=
      ⟨_,smul_inv_smul₀ t.ne' _⟩
    obtain ⟨g,g'⟩ := sh hq
    rw [zpow_add_one₀ (q_pos p).ne',mul_assoc] at g'
    exact smul_mem_smul_set ⟨(mul_lt_mul_iff_right₀ t).mp g,
      ((mul_lt_mul_iff_right₀ t).mp g').trans_le hb⟩
  rw [← w.M.wact.e_subset F hv ((F.slab_cell b).smul t) sv]
  apply Model.e_hush
  obtain ⟨d,hd,e⟩ := mem_hush.mp (h F)
  change Deep k d (w.M.wact.e F _ (w.x.wval g)) at e
  exact mem_hush.mpr ⟨_,mul_pos t hd,by simpa [w.M.phi_e F (F.slab_cell b),w.x.phi_wval,hg] using (deep_phi j).mpr e⟩


lemma Uniform.pad (h : Uniform p ϖ) (hw : w.Forward) (f bit : α → 𝓞 K)
    (hf : ∀ a, ϖ ∣ f a ∨ (p.val:𝓞 K) ∣ f a)
    (binary : ∀ a, bit a = 0 ∨ bit a = 1)
    (v : FinEmb K p) (b : Band) (hb : (p.val:ℝ) * b.a ≤ b.b)
    (ht : ∀ F : Frame S, w.Tag F (F.slab b) v 1 (f+bit)) :
    w.Quiet bit := by
  classical
  let g : α → Ainf p := fun a => if bit a = 0 then 0 else 1
  have he : (fun a => ghost 0 (g a)) = fun a => v (bit a) := by
    funext a; rcases binary a with h|h <;> simp [g,h]
  have hg : w.QuietThrough g 1 := by
    apply hush_shell g (by intro i a; simp only [g]; split <;> simp) 1 b hb
    intro F
    rw [hush_one]
    change ‖ghost 0 (w.M.wact.e _ _ (w.x.wval g))‖ < 1
    rw [w.M.ghost_e F (F.slab_cell b),w.x.ghost_wval,he,zpow_zero,one_smul]
    have hit := (w.tag_one F (F.slab_cell b) v _).mp (ht F)
    have e : (fun a => v ((f+bit) a)) = (fun a => v (f a)) + (fun a => v (bit a)) := by
      ext; simp
    rw [e,map_add,map_add] at hit
    rw [eq_neg_of_add_eq_zero_right hit,norm_neg]
    refine ((w.M.contraction F (F.slab_cell b) _).trans
      (w.x.bound _ padRadius_pos.le (fun a => le_padRadius v ?_))).trans_lt padRadius_lt


    apply (mem_padCenter ..).mp
    rcases hf a with ⟨x,e⟩|⟨x,e⟩ <;> rw [e] <;>
      apply Ideal.mul_mem_right <;> rw [mem_padCenter]
    · rw [h v]; exact padRadius_lt
    · simpa using cp_p_lt p
  apply World.quiet_of_separation hw
  intro a b h
  refine ⟨g,hg,?_⟩
  rcases binary a with ha|ha <;> rcases binary b with hb|hb <;> simp [g,ha,hb] at *

open Sharp.Encoder

@[no_expose] def layers (w : World S two α) (hw : w.Forward) (h : Uniform two ϖ) :
    Layers ϖ (padE K two) w where
  layer := layer ϖ
  top := top_unique (by intro x _; simp [mem_layer])
  anti _ _ le _ hx := (mem_layer ..).mpr ((pow_dvd_pow _ le).trans ((mem_layer ..).mp hx))
  mul := layer_mul
  stable n F U _ := stable w.M n F U
  step n x := by
    rw [mem_layer,map_mul,Over.map_ofR,mem_layer,h.step]
  two_mem := by
    rw [mem_layer,map_ofNat]
    simpa [two] using h.pow_dvd_p (A:=w.M.A)
  strict n x := by
    rw [mem_layer,mem_layer,mem_layer,map_pow]
    exact h.strict n _
  saturated := h.saturated
  silence := h.silence hw
  quiet_const _ _ := World.quiet_of_separation hw _ (by simp)
  quiet_pi := quiet_pi hw

  decode k f := by simpa [two] using h.decode hw k f
  pad f bit hf binary v b hb := h.pad hw f bit (by simpa [two]) binary v b (by simpa [two] using hb.le)

theorem encoderLocal : Local := by
  intro K _ _ _
  obtain ⟨ϖ,h⟩ := exists_uniform_all K two
  exact ⟨ϖ,padE K two,padE_pos,fun w hw => ⟨layers w hw h⟩⟩

end OAI.NumberTheory.RankCircuits.Tint
