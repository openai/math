/- Changed for OAI.NumberTheory.EllipticRank: import Packets directly. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.Target
public import OAI.NumberTheory.RankCircuits.Frost.Coat
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Batches

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square NumberField Module
variable {L : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

open Sharp

/-- Allowed pad charge per color per lane. Overhead etc. may be folded into w. -/
def duty (s : Stamp) (n : ℕ) (c g w diff : ℝ) :=
  s.m n * s.mu *
    (w + s.m n * (diff + c * log (2 / s.ell)) + c * g^6 / s.ell)

/-- Entropy loss allowance. -/
def bill (s : Stamp) (n : ℕ) (g colors : ℝ) :=
  s.m n * s.ell + colors * s.m n * exp (-g)

structure Swatch (k : Kit K) (w : ℝ) (s : Stamp) (n : ℕ) (σ : ΣK)
    (b : Batch P K) : Prop where
  mem (a i j) : Tin.In w (k.b.repr (b.signal a i) j)
  tag (i) : b.desk.Tagged (entry n s σ) (fun a => b.signal a i)

lemma rad_le (k : Kit K) {w : ℝ} (hw : 10 ≤ w) :
    HR.rad K ≤ exp (k.surcharge + w) := by
  apply (HR.rad_bound k.b k.nonneg (fun i σ => k.arch_bound σ i)).trans
  rw [Kit.surcharge, add_assoc, add_comm _ (1+w), exp_add, exp_add _ k.cost,
    exp_log (Nat.cast_pos.mpr Module.finrank_pos),mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1+w)]) (by positivity)

variable {c : ℝ} (pack : Packets P c) (k : Kit K) (s : Stamp) {n : ℕ}
variable {w g : ℝ}

include pack

lemma mono_paint (hn : 0 < s.m n) (hw : 10 ≤ w) (hg : 1 ≤ g) (σ : ΣK) :
    ∃ b : Batch P K, Swatch k w s n σ b ∧
      D*w - bill s n g D ≤ b.e ∧
      b.h ≤ duty s n c g (k.surcharge + w) (discFactor (s.m n) * (rdLog K / 2)) := by
  classical
  let e := k.b.equivFun.toAddEquiv
  let cube := Finset.univ.map (⟨Tin.embed e w, Tin.injective ..⟩ :
    (Arch K → Tin.X w) ↪ 𝓞 K)
  have good (a) (h : a ∈ cube) : Tin.Box e w a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact Tin.box_embed e w i
  obtain ⟨b,color,mem,en,ht⟩ := pack.branch σ.toAlgHom.toRingHom _ s.b_le _ hn
    _ (rad_le k hw) cube Finset.univ_nonempty.map
    (fun a h => k.size_fwd (fun i => (good a h i).abs.le)) _ hg
  refine ⟨b, ⟨fun a i => good _ (mem a i),color⟩, ?_,ht⟩
  simp only [cube, Finset.card_map, Finset.card_univ,Fintype.card_fun,
    Arch,Embeddings.card,Tin.X] at en
  rw [Fintype.card_fin, Nat.cast_pow, log_pow] at en
  rw [bill, ← sub_sub]
  apply le_trans _ en
  gcongr
  exact Tin.log_side_lo w

lemma all_paint (hn : 0 < s.m n) (hw : 0 ≤ w) (hg : 1 ≤ g) :
    ∃ b : Batch P K, (∀ σ, Swatch k w s n σ b) ∧
      D * (w - bill s n g 1) ≤ b.e ∧
      b.h ≤ D * duty s n c g w 0 := by
  let cube := Finset.univ.map (⟨Tin.put,Tin.inj_put w⟩ : Tin.X w ↪ ℤ)
  have good (a) (h : a ∈ cube) : Tin.In w a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact Tin.in_put i
  obtain ⟨b,color,mem,en,ht⟩ := pack.allColors _ s.b_le _ hn k.b _ hw
    cube Finset.univ_nonempty.map (fun a h => (good a h).abs.le) _ hg
  refine ⟨b,fun _ => ⟨fun a i j => good _ (mem a i j),color _⟩, ?_,
    by rw [duty,zero_add, ← mul_assoc]; exact ht⟩
  simp only [cube,Finset.card_map,Finset.card_univ,Tin.X,Fintype.card_fin] at en
  rw [bill,one_mul,← sub_sub]
  apply le_trans _ en
  gcongr
  exact Tin.log_side_lo w

omit pack
variable {k s} [PrismAPI] [IsGalois ℚ K]

lemma Swatch.copy {a b : Batch P K} {σ : ΣK} (h : Swatch k w s n σ a)
    (e : a.Copy b) : Swatch k w s n σ b where
  mem x i j := by
    obtain ⟨_,_,l⟩ := e.support x i
    rw [l]
    apply h.mem
  tag i := by
    obtain ⟨j,l⟩ := e.carries i
    exact (hue P n s σ).carry (h.tag j) l

variable [Grading P] (L) [Fintype L] [Nonempty L]

omit [PrismAPI] [IsGalois ℚ K] in
lemma align {T : Type} [Fintype T] (a : T → Batch P K) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (b : T → Batch.On P K (I × L)),
      ∀ t, (a t).Copy (b t).batch := by
  classical
  let d (t : T) := Equiv.piSplitAt t (fun t => (a t).I)
  exact ⟨(∀ t, (a t).I),inferInstance,inferInstance,fun t => (a t).spread
    ((Equiv.prodCongr (d t) (Equiv.refl L)).trans (Equiv.prodAssoc ..)),
    fun _ => Batch.copy_spread ..⟩

omit [PrismAPI] [IsGalois ℚ K] [Grading P] in
lemma batch_units {I : Type} [Fintype I] [Nonempty I] (b : Batch.On P K (I × L))
    (x : ℝ) : x / Nat.card I = Nat.card L * (x / b.batch.N) := by
  change x / _ = _ * (x / Fintype.card (I × L))
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Nat.cast_mul]
  have : (0 : ℝ) < Fintype.card L := by positivity
  field_simp

variable (k s)
include pack

lemma direct_load (hn : 0 < s.m n) (hw : 0 ≤ w) (hg : 1 ≤ g)
    (a : ΣK → Matrix L L K) :
    ∃ p : Load (dyeMask P n s a) (Bounds k 0 w),
      C * (w - bill s n g 1) ≤ p.floor ∧ p.price ≤ C * duty s n c g w 0 := by
  obtain ⟨a',sw,en,ht⟩ := all_paint pack k s hn hw hg
  let b := a'.spread (Equiv.refl (a'.I × L))
  have copy : a'.Copy b.batch := a'.copy_spread _
  have sw' (σ) := (sw σ).copy copy
  let f (x : b.α) (i : a'.I) : Rod K L × Rod K L := (0,fun j => b.signal x (i,j))
  have inj : Function.Injective f := fun _ _ h => b.inj
    (funext fun i => congrFun (congrArg Prod.snd (congrFun h i.1)) i.2)
  refine ⟨⟨a'.I,b.α,b.desk,f,?_,?_⟩,?_,?_⟩
  · intro i
    unfold f
    apply (dyeMask_vanish (b.desk.vanish_const _)).mpr
    exact fun σ j => (sw' σ).tag (i,j)
  · intro i x
    exact ⟨by simp [f,Fits], fun j => ((sw' 1).mem x (i,j.1) j.2).abs.le⟩
  · change _ ≤ b.desk.H f / Nat.card a'.I
    rw [b.desk.H_inj inj,batch_units L b,mul_comm D, mul_assoc]
    exact mul_le_mul_of_nonneg_left (en.trans_eq copy.e.symm) (by positivity)
  · change b.desk.ht / Nat.card a'.I ≤ _
    rw [batch_units L b,mul_comm D,mul_assoc (Nat.card L : ℝ) D]
    exact mul_le_mul_of_nonneg_left (copy.h.trans ht) (by positivity)

end OAI.NumberTheory.RankCircuits.Frost
