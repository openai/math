module

public import OAI.NumberTheory.ShaFiniteness.FS.Square
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
# Sending sections between widths

Identities between send maps can be checked at an arbitrarily long slot, since evaluation at
large enough length separates sections. In particular nonzero scalars send injectively; in a
square the prefix map (send by `1`) and radix shift (send by a power) give a direct sum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage Obj OAI.NumberTheory.HeckeWeil.AR Function
variable {D : Script}

namespace Script

variable (D)

-- Width inequalities for particular operations
theorem wc_one {w w' : ℝ} (h : w ≤ w') : w + (1 : D.R).cost D.n ≤ w' := by simpa

theorem wc_pow (q) {d w w'} (hd : 0 ≤ d) (h : w + d ≤ w') :
    w + (D.pow q d).cost D.n ≤ w' := by rwa [D.cost_pow _ hd]

theorem wc_gate (g : Gate) {w w' : ℝ} (h : w ≤ w') :
    w + (Op.gate g : D.R).cost D.n ≤ w' := by simpa

theorem wc_mul {f g : D.R} (hf : f.Good D.n) (hg : g.Good D.n) {u v w}
    (hv : v + f.cost D.n ≤ w) (hu : u + g.cost D.n ≤ v) :
    u + (f * g).cost D.n ≤ w := by linarith [hf.cost_mul_le hg]

theorem wc_add {f g : D.R} (hf : f.Good D.n) (hg : g.Good D.n) {u v}
    (h : u + f.cost D.n ≤ v) (k : u + g.cost D.n ≤ v) :
    u + (f + g).cost D.n ≤ v := by
  have := (hf.cost_add_le hg).trans (max_le (show _ ≤ v-u by linarith) (by linarith))
  linarith

theorem inverse_scalar {f : D.R} (hf : f.Rat D.n) (hsc : f.Scalar) (hne : f ≠ 0) :
    ∃ g : D.R, g.Rat D.n ∧ g.Scalar ∧ g*f = 1 ∧ f*g = 1 := by
  obtain ⟨x,rfl⟩ := hsc
  have hx : x ≠ 0 := by rintro rfl; simp at hne
  exact ⟨_,hf.inv,⟨_,rfl⟩,by simp [← Op.scalar_mul,hx],by simp [← Op.scalar_mul,hx]⟩

end Script

theorem BAction.vert_scalar_bijective {C : Stage} {V : C.Obj} (P : BAction D V)
    {f : D.R} (hf : f.Rat D.n) (hsc : f.Scalar) (hne : f ≠ 0) : Bijective (P.vert f) := by
  obtain ⟨g,hg,-,l,r⟩ := D.inverse_scalar hf hsc hne
  refine Hom.bijective_of_comp (g := P.vert g) ?_ ?_
  · change _ * _ = (1 : V ⟶ₒ V)
    rw [← P.vert_mul hg hf,l,P.vert_one]
  · change _ * _ = (1 : V ⟶ₒ V)
    rw [← P.vert_mul hf hg,r,P.vert_one]

namespace Cabinet

variable (C : Cabinet D) {f g : D.R} {u v w : ℝ}

theorem exists_long (w : ℝ) : ∃ s : C.menu, w ≤ s.val.width := by
  obtain ⟨n,hn⟩ := exists_nat_gt w
  exact ⟨C.long n,by rw [C.long_width]; linarith⟩

theorem ev_ext {x y : (C.V w).obj} (h : ∀ s, C.ev s w x = C.ev s w y) : x = y :=
  let ⟨_,hs⟩ := C.exists_long w; C.inj _ hs (h _)

theorem ev_send_apply (s) (hf : f.Good D.n) (hw : v + f.cost D.n ≤ w) (x) :
    C.ev s w (C.send f v w x) = (C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x

theorem send_zero (hw : v ≤ w) : C.send 0 v w = 0 :=
  Hom.ext fun _ => C.ev_ext fun s => by
    rw [C.ev_send_apply s Op.good_zero (by simpa)]
    simp

theorem send_add (hf : f.Good D.n) (hg : g.Good D.n) (h : v + f.cost D.n ≤ w)
    (k : v + g.cost D.n ≤ w) :
    C.send (f+g) v w = C.send f v w + C.send g v w :=
  Hom.ext fun _ => C.ev_ext fun s => by
    rw [C.ev_send_apply s (hf.add hg) (D.wc_add hf hg h k), Hom.add_apply, map_add,
      C.ev_send_apply s hf h, C.ev_send_apply s hg k, (C.slot s).vert_add hf.rat hg.rat]
    rfl

theorem send_mul (hf : f.Good D.n) (hg : g.Good D.n)
    (hv : v + f.cost D.n ≤ w) (hu : u + g.cost D.n ≤ v) :
    C.send (f*g) u w = (C.send f v w).comp (C.send g u v) :=
  Hom.ext fun _ => C.ev_ext fun s => by
    rw [C.ev_send_apply s (hf.mul hg) (D.wc_mul hf hg hv hu), Hom.comp_apply,
      C.ev_send_apply s hf hv, C.ev_send_apply s hg hu, (C.slot s).vert_mul hf.rat hg.rat]
    rfl

theorem send_comm (hf : f.Good D.n) (hg : g.Good D.n) (hc : Commute f g)
    (hv : v + f.cost D.n ≤ w) (hu : u + g.cost D.n ≤ v) {v'}
    (hv' : v' + g.cost D.n ≤ w) (hu' : u + f.cost D.n ≤ v') :
    (C.send f v w).comp (C.send g u v) = (C.send g v' w).comp (C.send f u v') := by
  rw [← C.send_mul hf hg hv hu, ← C.send_mul hg hf hv' hu', hc.eq]

theorem send_inj_of (hf : f.Good D.n) (hi : ∀ s, Injective ((C.slot s).vert f))
    (hw : v + f.cost D.n ≤ w) : Injective (C.send f v w) :=
  fun _ _ h => C.ev_ext fun s => hi s (by simp only [← C.ev_send_apply s hf hw, h])

theorem send_scalar_inj (hf : f.Good D.n) (hsc : f.Scalar) (hne : f ≠ 0) (hw : v + f.cost D.n ≤ w) :
    Injective (C.send f v w) :=
  C.send_inj_of hf (fun s => ((C.slot s).vert_scalar_bijective hf.rat hsc hne).1) hw

theorem send_pow_inj (q) {d} (hd : 0 ≤ d) (hw : v + d ≤ w) :
    Injective (C.send (D.pow q d) v w) :=
  C.send_inj_of (D.good_pow q hd) (fun s => ((C.slot s).vert_pow_bijective q d).1)
    (D.wc_pow q hd hw)

/-! ## Prefix inclusions -/

theorem ev_send_one (s) (hw : v ≤ w) : (C.ev s w).comp (C.send 1 v w) = C.ev s v := by
  rw [C.ev_send s Op.good_one (D.wc_one hw), (C.slot s).vert_one]
  rfl

theorem send_one_inj (hw : v ≤ w) : Injective (C.send 1 v w) :=
  C.send_inj_of Op.good_one (fun s => by rw [(C.slot s).vert_one]; exact injective_id) (D.wc_one hw)

@[simp] theorem send_one_self (w) : C.send 1 w w = 1 :=
  Hom.ext fun x => C.ev_ext fun s => DFunLike.congr_fun (C.ev_send_one s le_rfl) x

theorem send_comp_one (hf : f.Good D.n) (hv : v + f.cost D.n ≤ w) (hu : u ≤ v) :
    (C.send f v w).comp (C.send 1 u v) = C.send f u w := by
  rw [← C.send_mul hf Op.good_one hv (D.wc_one hu), mul_one]

theorem one_comp_send (hf : f.Good D.n) (hv : v ≤ w) (hu : u + f.cost D.n ≤ v) :
    (C.send 1 v w).comp (C.send f u v) = C.send f u w := by
  rw [← C.send_mul Op.good_one hf (D.wc_one hv) hu, one_mul]

theorem send_one_trans (hu : u ≤ v) (hv : v ≤ w) :
    (C.send 1 v w).comp (C.send 1 u v) = C.send 1 u w :=
  C.send_comp_one Op.good_one (D.wc_one hv) hu

theorem ev_surjective_mono (s) (hw : v ≤ w) (h : Surjective (C.ev s v)) :
    Surjective (C.ev s w) := by
  intro y
  obtain ⟨x,rfl⟩ := h y
  exact ⟨_,DFunLike.congr_fun (C.ev_send_one s hw) x⟩

/-! ## Nonpositive widths -/

theorem subsingleton_V (hw : w ≤ 0) : Subsingleton (C.V w).obj := by
  have h := C.radix ⟨2,Nat.prime_two⟩ le_rfl le_rfl (add_zero (0:ℝ)).symm
  erw [D.pow_zero, C.send_one_self, inf_idem] at h
  have z (x : (C.V 0).obj) : x = 0 :=
    Cut.mem_bot.mp (by rw [← h]; exact Hom.mem_range.mpr ⟨x,rfl⟩)
  exact ⟨fun _ _ => C.send_one_inj hw ((z _).trans (z _).symm)⟩

theorem bot_V (hw : w ≤ 0) (U : (C.V w).obj.Cut) : U = ⊥ :=
  le_bot_iff.mp (fun _ _ => Cut.mem_bot.mpr ((C.subsingleton_V hw).elim ..))

theorem zero_len_V (hw : w ≤ 0) (U : (C.V w).obj.Cut) : len U = 0 := by
  rw [C.bot_V hw U, Cut.len_bot]

theorem zero_vol_V (hw : w ≤ 0) : (C.V w).obj.vol = 0 :=
  C.zero_len_V hw ⊤

end Cabinet

namespace Square

variable (S : Square D) {v w : ℝ}

theorem V_vol_eq (hw : 0 ≤ w) : (S.V w).obj.vol = w :=
  (S.V_vol _).trans (max_eq_left hw)

theorem V_len_le (hw : 0 ≤ w) (U : (S.V w).obj.Cut) : len U ≤ w :=
  U.len_le_vol.trans_eq (S.V_vol_eq hw)

theorem ev_bijective (s) : Bijective (S.ev s s.val.width) :=
  ⟨S.inj s le_rfl,Hom.surjective_of_injective (S.inj s le_rfl)
    ((S.V_vol_eq s.val.width_pos.le).trans (S.slot_vol s).symm)⟩

theorem ev_surjective (s : S.menu) (hw : s.val.width ≤ w) : Surjective (S.ev s w) :=
  S.ev_surjective_mono s hw (S.ev_bijective s).2

theorem radix_sup (q) {d} (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (S.send 1 d w).range ⊔ (S.send (D.pow q d) v w).range = ⊤ := by
  have h := len_val (S.send 1 d w).range (S.send (D.pow q d) v w).range
  rw [S.radix q hd hv hw,Cut.len_bot] at h
  refine eq_of_len_eq le_top ?_
  rw [len_top, S.V_vol_eq (by linarith)]
  have a : len (S.send 1 d w).range = d := by
    rw [← Hom.map_top, Hom.len_map_of_injective (S.send_one_inj (by linarith)), len_top,
      S.V_vol_eq hd]
  have b : len (S.send (D.pow q d) v w).range = v := by
    rw [← Hom.map_top, Hom.len_map_of_injective (S.send_pow_inj q hd (by linarith)), len_top,
      S.V_vol_eq hv]
  linarith

end Square
end OAI.NumberTheory.ShaFiniteness
