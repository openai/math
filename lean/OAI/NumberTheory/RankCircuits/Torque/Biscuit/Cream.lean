/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Bite
public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Score
public import OAI.NumberTheory.RankCircuits.Assembly.Dance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

open Ballet Sticky


variable {d : Recipe} {q : Strip} {ε : ℝˢ}

lemma band_eq (d q a b i) :
    band d q a b i = std a + std b * (color d q i * jitterU i) := by standardize; rfl

lemma band_small (d q a b i) :
    band d q a b i ≼ 1 := by
  rw [band_eq]; xtrop only [color_sign d q i, u_abs i]

lemma band_tones (d q a b) (u : ℝˢ) :
    tones (u • band d q a b) ≤ (comb : ℝˢ) * 2 := by
  apply tones_le _ (iid _)
  intro i j h c
  standardize with h c
  simp only [id_eq] at c h
  simp [c,h]

lemma band_print (d q a b) :
    Printable Camp.main.G (band d q a b) := by
  have t := band_tones d q a b 1
  rw [one_smul] at t
  exact ⟨by xtrop only [t], fun i => by xtrop only [band_small d q a b i]⟩

lemma cue_eq (d q ε j k i t) :
    cue d q ε j k i t = ε / std (d.N:ℝ) *
      (color d q t * (std k - (std (riff j i) + std d.η * (color d q t * jitterU t)))) := by
  standardize; rfl


variable (d q) {j : ℕ}

lemma cue_small (e : Oval ε) (k i t) :
    cue d q ε j k i t ≺ 1 := by
  rw [cue_eq]; xtrop only [e,color_sign d q t,u_abs t]

lemma marker_small (e : Oval ε) (j t) :
    ((marker d q j ε t : ℝˢ)/shearBase) ≺ 1 := by
  xtrop only [e,marker_bound d q j e.1.le t]

def chime (ε : ℝˢ) (k : ℝ) :=
  (tempo d ε * (std k + std (beat d 0 : ℝ))) • color d q

lemma pitch (e : Oval ε) (p : 0 < j) (u : j ≤ d.N) (k i t) :
    |(marker d q (reg j i) ε t : ℝˢ)/shearBase + cue d q ε j k i t - chime d q ε k t|
      ≤ (Q 0)⁻¹ := by
  have h : (beat d (reg j i):ℝ) = beat d 0 + riff j i := by
    cases i with
    | store => simp [reg,riff]
    | main =>
      change (beat d j:ℝ) = _ + (_ + _)
      exact_mod_cast show beat d j = beat d 0 + (j + 2) from by have := beat_diff d j p u; omega
  have eq : chime d q ε k t = ε/std (d.N:ℝ) * tune d q (reg j i) t + cue d q ε j k i t := by
    rw [cue_eq,tune_eq,h]
    rcases color_sign d q t with a|a <;> unfold chime <;> standardize with a <;> simp [a] <;> ring
  rw [eq,add_sub_add_right_eq_sub]
  xtrop only [marker_phase d q (reg j i) (show ε ≼ 1 by xtrop) t]

def stageBin (b : Bool) : Bin := if b then .store else .main

private lemma schmutz {S T : NSA.Obj.{0}} [HIdx S] [HIdx T] {X : Paint S} {A B : Paint T}
    (h : ∀ i, ∃ t, X i = A t ∨ X i = B t) :
    tones X ≤ tones A + tones B := by
  standardize with h
  norm_cast
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le ..)
  simp [Finset.subset_iff]
  intro i; obtain ⟨t,a|a⟩ := h i
  · exact .inl ⟨t,a.symm⟩
  · exact .inr ⟨t,a.symm⟩

variable [PlaceAPI] {z : Archive} {F : Cab z}

variable (F) {A : NSA.Obj.{0}}

def wrap (f : lane ⟶ᵢ A) := icomp f (hpGet F.air.mix)
def braid (f : Bin → (lane ⟶ᵢ A)) :=
  hsplice (hpGet (pinion F)) (wrap F (f .main)) (wrap F (f .store))

def spout (s : z.Spect) : Bin := if F.air.probe s = std true then .store else .main

lemma braid_eq (f : Bin → (lane ⟶ᵢ A)) (s) :
    braid F f s = f (spout F s) (F.air.mix s) := by
  rw [braid,hsplice_apply,pinion,spout]
  split <;> rw [wrap,icomp_apply]

lemma wrap_tin (f : lane ⟶ᵢ A) : OnTin F (wrap F f) := by
  intro i j e _
  rw [wrap,icomp_apply,icomp_apply]
  exact congrArg _ e

lemma braid_tin (f : Bin → (lane ⟶ᵢ A)) : OnTin F (braid F f) := by
  intro i j e h
  rw [braid_eq,braid_eq,e,spout,spout,h]

lemma braid_take (f : Bin → (lane ⟶ᵢ A)) (i : Bool) :
    (pinion F).take i (braid F f) = wrap F (f (stageBin i)) := by
  have h := F.air.orth_mix_probe.symm
  cases i <;> simp only [stageBin, Bool.false_eq_true,↓reduceIte, braid,pinion,wrap]
    <;> standardize with h
    <;> funext s
    <;> simp [splice]
    <;> exact congrArg _ (h.free _ _)

def icing (R : Card) := braid F (fun i => band d q (R.b i) (R.m i))

lemma icing_strike (R : Card) :
    icing d q F R = strike d q (hpGet F.air.mix) (hpGet F.air.probe) R := by
  have e i : band d q (R.b i) (R.m i) = strokeLane d q R i := by standardize; rfl
  simp only [icing, braid, e]; rfl

omit [PlaceAPI] in
lemma smul_apply {S : NSA.Obj.{0}} (u : ℝˢ) (f : Paint S) (i) :
    (u • f) i = u * f i := by standardize; rfl

lemma icing_few (R : Card) (u : ℝˢ) :
    tones (u • icing d q F R) ≤ z.main.G.v := by
  let f i := u • band d q (R.b i) (R.m i)
  apply le_trans (schmutz (A:=f .main) (B:=f .store) ?_)
  · dsimp [f]
    xtrop only [band_tones d q (R.b .main) (R.m .main) u,
                band_tones d q (R.b .store) (R.m .store) u]
  · intro s; refine ⟨F.air.mix s, ?_⟩
    dsimp [f]
    rw [smul_apply,icing,braid_eq,smul_apply,smul_apply]
    cases spout F s <;> simp

lemma icing_small (R : Card) {u : ℝˢ} (hu : u ≺ 1) (s) :
    |(u • icing d q F R) s| ≤ 1 := by
  rw [smul_apply,icing,braid_eq]
  generalize spout F s = i
  xtrop only [hu,band_small d q (R.b i) (R.m i) (F.air.mix s)]


lemma icing_take (R : Card) (i : Bool) :
    (pinion F).take i (icing d q F R) =
      wrap F (band d q (R.b (stageBin i)) (R.m (stageBin i))) :=
  braid_take F _ _

lemma icing_vote (R : Card) (i : Bool) (δ : ℝ) (e : Oval ε) :
    (pinion F).take i (ε⁻¹ • ((ε * std δ) • icing d q F R)) =
      wrap F (band d q (δ * R.b (stageBin i)) (δ * R.m (stageBin i))) := by
  rw [← mul_smul, inv_mul_cancel_left₀ e.1.ne']
  have h := icing_take d q F R i
  generalize icing d q F R = g at h ⊢
  unfold wrap at *
  generalize R.b (stageBin i) = b at *
  generalize R.m (stageBin i) = m at *
  standardize with h
  funext s
  have t := congrFun h s
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at t ⊢
  rw [t]
  ring

def ribbon (s : Slot) (a b : ℝ) :=
  (F.board s).stripe (band d q a b)

lemma ribbon_striped {s} (e : Oven ε s) (a b : ℝ) :
    (z.helm s).Striped (wrap F (band d q a b)) (ribbon d q F s a b) := by
  apply (Pas.Board.striped_focus F.air.mix (band d q a b) _).mp
  exact (e.wire.focus F.air.mix).stripe (band_print ..)
