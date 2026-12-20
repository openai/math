/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Chant
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Sweep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Harp Arena
set_option synthInstance.maxSize 4096

theorem moderate_nat {i n : ℕˢ} {G : Scale} (hn : G.Mod n) (hi : i ≤ n) : G.Mod i := by
  have : (i:ℝˢ) ≤ n := by standardize with hi; exact_mod_cast hi
  trop

variable (z : Archive) [z.Ukulele]
  {X Y : z.Z.Pt} {u : Line z.E} {n : ℕˢ}

theorem noise_pow_shift (a : Soft u) (hn : topS.Mod n) (X k) :
    z.noise (u^n) X (X.shift (topS.res n * k)) ≤
      topS.res n * z.noise u X (X.shift k) := by
  let f (i : ℕˢ) := z.noise (u^i) X (X.shift (topS.res ((min i n : ℕˢ) : ℝˢ) * k))
  have lf : Legal f := by
    change Legal (fun i : ℕˢ => z.noise (u^i) X
      (X.shift (topS.res' _ (moderate_nat hn (min_le_right i n)) * k)))
    legal
  have e : f 0 = 0 := by
    unfold f
    rw [show u^(0:ℕˢ) = 1 by standardize; simp, noise_one,
      show ((min 0 n : ℕˢ) : ℝˢ) = 0 by standardize; simp]
    simp
  rw [show z.noise (u^n) X (X.shift (topS.res n * k)) = f n - f 0 by rw [e]; simp [f]]
  apply Pt.total_budget f hn _ lf
  intro i hi
  have l : i+1 ≤ n := by standardize with hi; omega
  have m := moderate_nat hn hi.le
  have r : topS.res ((i+1:ℕˢ):ℝˢ) = topS.res i + 1 := by
    rw [show ((i+1:ℕˢ):ℝˢ) = i+1 by standardize; simp]; rtrop
  unfold f
  rw [min_eq_left l,min_eq_left hi.le,r,add_mul,one_mul,add_comm _ k,
    show u^(i+1) = u^i*u by standardize; exact pow_succ ..,sub_le_iff_le_add',← Pt.shift_shift]
  refine (z.noise_mul (a.pow (by trop)) a X (X.shift (topS.res i * k)) _).trans ?_
  rw [noise_shift]

theorem Transmits.pow_shift {z : Archive} [z.Ukulele] {u X k} (h : z.Transmits u X (X.shift k))
    (hn : topS.Mod n) : z.Transmits (u^n) X (X.shift (topS.res n * k)) :=
  ⟨h.soft.pow (by trop),by cash [z.noise_pow_shift h.soft hn X k,h.noise]⟩

theorem noise_pow (a : Soft u) (hn : topS.Mod n) (X) :
    z.noise (u^n) X X ≤ topS.res n * z.noise u X X := by
  simpa using z.noise_pow_shift a hn X 0

variable {z}

private theorem pitch_thru (a : Vivid u) (v) (b : Vivid v) (k)
    (h : z.sound v X ≤ X.shift k) :
    z.sound v (z.sound u X) ≤ (z.sound u X).shift k := by
  rw [← Arena.Obj.Iso.mul_apply,
    (z.sounds_comm _ (z.mem_sounds b) _ (z.mem_sounds a)).eq, Arena.Obj.Iso.mul_apply,
    ← Arena.Obj.Iso.map_shift]
  exact ((z.sound u).le_iff ..).mpr h

def Keeps (X Y : z.Z.Pt) :=
  ∀ v, Vivid v → ∀ k, z.sound v X ≤ X.shift k → z.sound v Y ≤ Y.shift k

theorem Keeps.mellow (h : Keeps X Y) {I : NSA.Obj.{0}} {c : ToneSpace z.E ⟶ᵢ I}
    (x : z.Mellow c X) : z.Mellow c Y := by
  intro v a d
  refine Pt.eq_of_le_of_tr_ge ?_ (by rw [Arena.Obj.Iso.tr])
  simpa using h v a 0 (by simp [x v a d])

theorem Keeps.through (h : Keeps X Y) (a : Vivid u) (k)
    (t : z.Transmits u X (X.shift k)) :
    z.Transmits u Y (Y.shift k) := by
  rw [z.transmits_sound a] at *
  exact h _ a _ t

private theorem sound_pow_zero (u : Line z.E) (X) :
    z.sound (u^(0:ℕˢ)) X = X := by
  rw [show u^(0:ℕˢ) = 1 by standardize; simp,sound_one]; rfl

private theorem sound_pow_succ (a : Vivid u) {i : ℕˢ} (m : topS.Mod i) (X) :
    z.sound (u^(i+1)) X = z.sound (u^i) (z.sound u X) := by
  rw [show u^(i+1) = u^i*u by standardize; exact pow_succ ..,z.sound_mul (a.pow (by trop)) a]
  rfl

theorem grow (a : Vivid u) (hn : topS.Mod n) (X : z.Z.Pt) :
    ∃ U, X ≤ U ∧ Keeps X U ∧ U.tr - X.tr ≤ topS.res n * z.noise u X X ∧
      ∀ i ≤ n, z.Transmits (u^i) X U := by
  obtain ⟨U,_,h,g,f,_⟩ := Pt.sweep (fun i => z.sound (u^i) X) (by legal) hn
  rw [sound_pow_zero] at f
  exact ⟨U, by simpa only [sound_pow_zero] using (h 0 (by standardize; omega)).1,
    fun v b k r => (g _ _ fun i hi =>
      pitch_thru (a.pow (by trop [moderate_nat hn hi])) v b k r).1,
    f _ fun i hi => by
      rw [sound_pow_succ a (moderate_nat hn hi.le),z.noise_sound a,Obj.Iso.owe],
    fun i hi => (z.transmits_sound (a.pow (by trop [moderate_nat hn hi])) _ _).mpr (h i hi).1⟩

theorem erode (a : Vivid u) (hn : topS.Mod n) :
    ∃ W, W ≤ X ∧ Keeps X W ∧ W.tr ≥ X.tr - topS.res n * z.noise u X X ∧
      ∀ i ≤ n, z.Transmits (u^i) W X := by
  obtain ⟨_,W,p,m,_,f⟩ := Pt.sweep (fun i => z.sound (u⁻¹^i) X) (by legal) hn
  rw [sound_pow_zero] at f
  refine ⟨W,by simpa only [sound_pow_zero] using (p 0 (by standardize; omega)).2,?_,?_,?_⟩
  · intro v b k r
    exact (m _ _ fun i hi =>
      pitch_thru (a.inv.pow (by trop [moderate_nat hn hi])) v b k r).2
  · have g := f (z.noise u X X) (fun i hi => by
      rw [sound_pow_succ a.inv (moderate_nat hn hi.le),Obj.Iso.owe,
        z.sound_inv a,z.noise_sound a,← (z.sound u).owe X _,Obj.Iso.apply_inv_apply])
    exact sub_le_comm.mp g
  · intro i hi
    have b : Vivid (u^i) := a.pow (by trop [moderate_nat hn hi])
    refine (z.transmits_sound b _ _).mpr ?_
    have r := (p i hi).2
    rw [show u⁻¹^i = (u^i)⁻¹ by standardize; ext; simp,z.sound_inv b] at r
    have s := ((z.sound (u^i)).le_iff ..).mpr r
    rwa [Obj.Iso.apply_inv_apply] at s

end OAI.NumberTheory.RankCircuits.Archive
