module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass
public import OAI.NumberTheory.RankCircuits.Cipher.Fan

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Cipher
open NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth Ramp Tunnel Arena.Pt
open scoped Rack

section
variable {n : ℕ} {P B : Type} [Nonempty B] (X : P → Fin n → B)

def showFirst (k : ℕ) (p : P) (i : Fin n) : B :=
  if i.val < k then X p i else Classical.ofNonempty

theorem showFirst_eq (k) (p q : P) :
    showFirst X k p = showFirst X k q ↔ ∀ i : Fin n, i.val < k → X p i = X q i := by
  rw [funext_iff]
  apply forall_congr'
  intro i; by_cases h : i.val < k <;> simp [showFirst,h]

theorem showFirst_full : showFirst X n = X := by
  funext p i; simp [showFirst]

theorem showFirst_succ (i : Fin n) :
    Same (showFirst X (i.val+1)) (fun p => (showFirst X i.val p,X p i)) := by
  constructor
  · rintro p q h
    simp only [Prod.mk.injEq,showFirst_eq] at h ⊢
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with a|a
    · exact h.1 j a
    · rw [Fin.ext a]; exact h.2
  · rintro p q h
    simp only [Prod.mk.injEq,showFirst_eq] at h ⊢
    exact ⟨fun j hj => h j (by omega),h i (by omega)⟩

theorem showFirst_indep [Finite B] [Nonempty P] [Finite P] (u : Uniform X) (i : Fin n) :
    Indep (showFirst X i.val) (fun p => X p i) := by
  have m : Mutual (fun j p => X p j) := Mutual.of_uniform u
  apply (m {j | j.val < i.val}).of
  · exact fun a b h => (showFirst_eq ..).mpr fun j e => congrFun h ⟨j,e⟩
  · exact fun a b h => congrFun h ⟨i,by simp⟩

end

namespace Strip
variable {B : Obj.{0}} [n : Nonempty B]

@[internal] def fold {E : EC.Env} (S : Strip E B) (k : ℕˢ) : Packet E ⟶ᵢ Mask ⟶ᵢ B :=
  ★(letI := n; showFirst S.sheet k)
variable
  {z : Archive} [z.Ukulele] [z.Printer] [z.PrinterOK] [z.Weld]
set_option linter.unusedSectionVars false

variable {S : Strip z.E B}

theorem Ready.fan [f : HFinite B] (r : S.Ready) (a : Terse B) (b : Terse S) :
    Fan (fun i => z.ray (S.cell i)) (fun k => z.ray (S.fold k)) (z.shadowMT S.hide) (info B) := by
  have endp : S.fold maskCount = S.sheet := by standardize with n; exact showFirst_full _
  constructor
  · legal
  · rw [← z.ray_nil]
    apply z.ray_congr
    standardize with n
    exact ⟨fun p q _ => (showFirst_eq ..).mpr (by simp),fun p q _ => rfl⟩
  · intro i
    rw [z.ray_congr (Y:=Leaf.joint (S.fold (hval i)) (S.cell i))
      (by standardize with n; exact showFirst_succ ..)]
    have u := r.2.1
    exact (z.ray_joint (by standardize with n f u; exact showFirst_indep _ u i) (by brief) (by brief)).weaken (by rtrop)
  · rw [endp]; rtrop [z.shadowMT_ray r.2.2 (by brief)]
  · have c : hcard Mask = maskCount := by standardize; simp
    rw [endp,gain_sq,← maskCount_cast,← c,← info_array,← r.2.1.H_eq]
    rtrop [z.ray_sq S.sheet (by brief)]

variable [HFinite B]

structure Meter (S : Strip z.E B) (θ : ℝˢ) : Prop where
  ready : S.Ready
  terseB : Terse B
  terse : Terse S
  info : Ramp.info B ≤ Q 498
  nonneg : 0 ≤ θ
  le : θ ≤ gain
  cost : (z.mt.d (z.shadowMT S.hide)).val ^ 2 =ₐ[gS.v] θ^2 * (breadth * Ramp.info B)

variable {θ : ℝˢ}

theorem Meter.norm (m : Meter S θ) :
    (z.mt.d (z.shadowMT S.hide)).val =ₐ[gS.v] θ * hsqrt (breadth * Ramp.info B) := by
  have e : (θ * hsqrt (breadth * Ramp.info B))^2 = θ^2 * (breadth * Ramp.info B) := by
    rw [mul_pow]
    xtrop only [info_nonneg B]
  have c := m.cost
  rw [← e] at c
  xrtrop only [m.nonneg,c]

theorem Meter.pair (m : Meter S θ)
    {x : Packet z.E ⟶ᵢ B} {d} (read : S.Reads x d) (td : Terse d)
    {Y : z.Z.Pt} (close : (Y.d z.mt).val ≺ Q 498)
    (hidden : ∀ i, Y.Near gS (z.driveActor (S.mat i) Y)) :
    (Y.pair (z.ray x)).val ≤ₐ[Q 499] θ * gain * Ramp.info B := by
  let U := z.permActor (tail d)
  have p : gS.Mod (U Y).norm.val := by
    rw [Arena.Obj.Iso.norm]
    rtrop [abs_norm_sub Y z.mt,z.box_mt.norm_sq,z.mass_Z]
  refine (m.ready.fan m.terseB m.terse).cap (Y:=U Y) (by rtrop)
    (info_nonneg B) m.info m.nonneg m.le p ?_ ?_
  · let x := z.shadowMT S.hide
    change ((U Y).d x).val ≤ _
    have h := d_triangle (U Y) (U x) x
    rw [Arena.Obj.Iso.d] at h
    have hx : (U x).Near pressS x := read.fixes td
    have hn : _ =ₐ[gS.v] _ := m.norm
    change (z.mt.d x).val =ₐ[gS.v] _ at hn
    rtrop [d_triangle Y z.mt x]
  · intro i
    let r := z.driveActor (S.mat i)
    let v := U (r (z.ray x))
    rw [← r.pair Y,← U.pair]
    have n : v.Near gS _ := ((read.decodes td m.terseB m.terse i).weaken (show gS ≤ _ by trop))
    have b : gS.Mod v.norm.val := by
      rw [Arena.Obj.Iso.norm,Arena.Obj.Iso.norm]
      rtrop [(z.box_ray x).norm_sq,z.mass_Z]
    have hv : (U Y).Near gS (U (r Y)) := (hidden i).iso U
    change ((U (r Y)).pair v).val ≤ₐ[_] _
    rtrop only [hv.pair_one b,n.pair_one p,pair_comm v (U Y)]

end Strip
end Cipher
end OAI.NumberTheory.RankCircuits
