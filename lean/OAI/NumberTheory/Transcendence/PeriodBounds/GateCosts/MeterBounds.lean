module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeter
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PanelTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Accounting for the meter

Stage representation, identities, changes of labels,
packs and refold.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT
open scoped Alphabet unitInterval

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
variable {X Y Q R : Type} [Alphabet X] [Alphabet Y]

attribute [local instance low] Fintype.ofFinite

section
variable [Fintype X] [ft : Fintype Q] [de : DecidableEq Q] [Nonempty Q] [F.Admit Q]

open Classical
lemma charge_zero_stage (u : ℝ) (a : F.A X) (p : X → Q → ℂ) :
    charge F u a p = (lens F 0 X Q).fee (seat F a Q u) (choir F X Q 0 p) := by
  exact congrArg₂ (fun f d => (lens F 0 X Q).fee (seat F a Q u) (@choir F X Q _ _ f d _ 0 p))
    (Subsingleton.elim (Fintype.ofFinite Q) ft)
    (Subsingleton.elim (fun _ _ => Classical.propDecidable _) de)

variable [F.MatchedTemperature] [PreservesMeans]

lemma charge_stage (u : ℝ) (a : F.A X) (p : X → Q → ℂ) (n : ℕ) :
    charge F u a p = (lens F n X Q).fee (seat F a Q u) (choir F X Q n p) := by
  rw [charge_zero_stage,Cart.fee, Cart.fee]
  exact congrArg (fun x => dist x (seat F a Q u))
    (congrFun ((liftedGateBounds F X Q (fun x => wave fun q => F.k * p x q)).act n).symm (seat F a Q u))

lemma lens_usable (n : ℕ) (p : X → Q → ℂ) :
    (lens F n X Q).Usable (choir F X Q n p) :=
  (liftedGateBounds ..).usable n

end

abbrev fabric (n : ℕ) (a : F.A X) : Panel F n n X :=
  ⟨black F n X,F.R.embed a⟩

abbrev quantumPanel (n : ℕ) (Q : Type) [Finite Q] [Nonempty Q] [F.Admit Q] (u : ℝ) :
    Panel F n n Q :=
  ⟨white F n Q,frost F Q u⟩

open Panel

section
variable (n : ℕ)

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma patch_strict [Finite Q] [Nonempty Q] [Finite R] [Nonempty R]
    (a : Panel F n n Q) (b : Panel F n n R) (e : Q ≃ R)
    (g : a.cart.reel ⇝ b.cart.reel) (s : Reel.Strict g)
    (h : run g a.x = b.x)
    (w : ∀ j, F.hatch (g.g n) j = invG (a.cart.board j) ⨟ F.mapG n e ⨟ b.cart.board j) :
    a.Link b e := by
  rw [Link,← h]
  exact .strict g s w

lemma fabric_run (e : X ≃ Y) (a : F.A X) :
    (fabric F n a).Link (fabric F n (run e a)) e :=
  patch_strict F n _ _ _ (F.oldMap e) Reel.strict_ok (F.R.embed_run e a).symm
    (fun _ => by focus_hatch; hatch!; intros; rfl)

lemma fabric_pack (a : F.A X) (b : F.A Y) :
    ((fabric F n a).pair (fabric F n b)).Link (fabric F n (a ⊠ b)) (.refl _) :=
  patch_strict F n _ _ _ (F.oldZip X Y) Reel.strict_ok (F.R.embed_pack a b).symm
    (fun _ => by focus_hatch; hatch!; intros; rfl)

variable [Finite Q] [Nonempty Q] [F.Admit Q] [Finite R] [Nonempty R] [F.Admit R]

lemma icepane_map (e : Q ≃ R) (u : ℝ) :
    (quantumPanel F n Q u).Link (quantumPanel F n R u) e :=
  patch_strict F n _ _ _ (F.freshMap e) Reel.strict_ok (F.map_tile e u u)
    (fun _ => by focus_hatch; hatch!; intros; rfl)

lemma icepane_pack [F.Admit (Q × R)] (u : ℝ) :
    ((quantumPanel F n Q u).pair (quantumPanel F n R u)).Link (quantumPanel F n (Q × R) u) (.refl _) :=
  patch_strict F n _ _ _ (F.freshZip Q R) Reel.strict_ok (F.zip_tile ..)
    (fun _ => by focus_hatch; hatch!; intros; rfl)

end

open Classical
variable [PreservesMeans] [F.MatchedTemperature]

section
variable [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] [Nonempty Q] [F.Admit Q]

lemma record (n : ℕ) (u : ℝ) (a : F.A X) (p : X → Q → ℂ) :
    ((fabric F n a).pair (quantumPanel F n Q u)).Stamp (Function.uncurry p) (charge F u a p) :=
  (duet_iff ..).mpr ⟨lens_usable F n p,(charge_stage F u a p n).symm⟩

lemma records (n : ℕ) (u : ℝ) (a : F.A X) (p : X → Q → ℂ) {r : ℝ}
    (s : ((fabric F n a).pair (quantumPanel F n Q u)).Stamp (Function.uncurry p) r) :
    charge F u a p = r :=
  (record F n u a p).unique s

end

section
variable [Finite Q] [Nonempty Q] [F.Admit Q] [Finite R] [Nonempty R] [F.Admit R]

lemma charge_run (u : ℝ) (e : X ≃ Y) (a : F.A X) (p : Y → Q → ℂ) :
    charge F u (run e a) p = charge F u a (p ∘ e) :=
  records F 0 u _ _ ((record F 0 u a (p ∘ e)).pass
    ((fabric_run ..).pair (link _)) (fun _ => rfl))

lemma charge_perm (u : ℝ) (a : F.A X) (e : Q ≃ R) (p : X → R → ℂ) :
    charge F u a (fun x q => p x (e q)) = charge F u a p :=
  (records F 0 u _ _ ((record F 0 u a (fun x q => p x (e q))).pass
    ((link _).pair (icepane_map ..)) (fun _ => rfl))).symm

lemma charge_left (u : ℝ) (a : F.A X) (b : F.A Y) (p : X → Q → ℂ) :
    charge F u (a ⊠ b) (fun x => p x.1) = charge F u a p := by
  apply records F 0
  exact ((record F 0 u a p).left (fabric F 0 b)).pass
    ((((assoc ..).trans ((link _).pair (swap ..))).trans (assoc ..).symm).trans
      ((fabric_pack ..).pair (link _))) (fun _ => rfl)

lemma charge_larger [F.Admit (Q × R)] (u : ℝ) (a : F.A X) (p : X → Q → ℂ) :
    charge F u a (fun x (q : Q × R) => p x q.1) = charge F u a p := by
  apply records F 0
  exact ((record F 0 u a p).left (quantumPanel F 0 R u)).pass
    ((assoc ..).trans ((link _).pair (icepane_pack ..))) (fun _ => rfl)

lemma charge_pack [F.Admit (Q × R)] (u : ℝ) (a : F.A X) (b : F.A Y)
    (p : X → Q → ℂ) (v : Y → R → ℂ) :
    charge F u (a ⊠ b) (fun x (q : Q × R) => p x.1 q.1 + v x.2 q.2)^2 =
      (charge F u a p)^2 + (charge F u b v)^2 := by
  rw [records F 0]
  · exact Real.sq_sqrt (by positivity)
  · exact ((record F 0 u a p).pair (record F 0 u b v)).pass
      ((grid ..).trans ((fabric_pack ..).pair (icepane_pack ..))) (fun _ => rfl)

end

namespace Panel

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [PreservesMeans] [F.MatchedTemperature]
variable {F} {n : ℕ}

def Hop [Finite Q] [Nonempty Q] [Finite R] [Nonempty R]
    (a : Panel F n n Q) (b : Panel F (n+1) (n+1) R) (e : Q ≃ R × R) : Prop :=
  Transit a.cart b.cart (fun _ => F.mapG n e ⨟ invG (F.zipG n R R) ⨟ F.nextG n R) a.x b.x

lemma Hop.pair [Finite Q] [Nonempty Q] [Finite R] [Nonempty R]
    {U V : Type} [Finite U] [Nonempty U] [Finite V] [Nonempty V]
    {a : Panel F n n Q} {b : Panel F (n+1) (n+1) R} {e : Q ≃ R × R}
    {c : Panel F n n U} {d : Panel F (n+1) (n+1) V} {f : U ≃ V × V}
    (h : a.Hop b e) (k : c.Hop d f) :
    (a.pair c).Hop (b.pair d) ((Equiv.prodCongr e f).trans (Equiv.prodProdProdComm ..)) :=
  (((a.zip c).symm.trans (Transit.pair h k)).trans (b.zip d)).same
    (fun _ => by apply reflect_invG; focus_hatch; hatch!; intros; rfl)

lemma Stamp.hop [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype R] [DecidableEq R] [Nonempty R]
    {a : Panel F n n Q} {b : Panel F (n+1) (n+1) R} {e : Q ≃ R × R}
    {p : Q → ℂ} {s} (h : a.Stamp p s)
    (t : a.Hop b e) {r : R → ℂ} (hr : ∀ q, p q = r (e q).1 + r (e q).2) :
    b.Stamp r (s / √2) := by
  rw [show s / √2 = Reel.shrink (n+1) / Reel.shrink n * s by
    rw [Reel.shrink_succ]; have := Reel.shrink_pos n; field_simp]
  apply Invoice.via h t
  intro
  have p_eq : note F p = wire e.symm ((note F r).kronecker (note F r)) := by
    simp only [note,wave_kron,wire_wave]
    apply congrArg
    funext
    simp [hr,mul_add]
  rw [ride_next, p_eq,ride_wire,ride_kron,e.symm_symm]
  have k : F.mapG n e.symm = invG (F.mapG n e) := by focus_hatch; hatch!; intros; rfl
  rw [k]
  change _ = _
  circuit

end Panel

section
omit [PreservesMeans] [F.MatchedTemperature]
variable [Finite Q] [Nonempty Q] {n : ℕ}

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma hop_zip (a : Panel F n n (Q × Q)) (b : Panel F (n+1) (n+1) Q)
    (hb : b.cart.reel.birth ≤ n)
    (z : b.cart.reel ◇ b.cart.reel ⇝ a.cart.reel) (s : Reel.Strict z)
    (h : b.x = Reel.emit hb (run (invG z) a.x))
    (w : ∀ j, F.hatch (invG (z.g n) ⨟ b.cart.reel.next hb) j =
      invG (a.cart.board j) ⨟
        (F.mapG n (.refl _) ⨟ invG (F.zipG n Q Q) ⨟ F.nextG n Q) ⨟ b.cart.board j) :
    a.Hop b (.refl _) := by
  refine ⟨_,w,?_⟩
  rw [h, Reel.emit_apply,
    ← Reel.perform_gate (invG z) a.cart.birth (max_le hb hb) (fun n _ => (s n).inv),
    ← Reel.perform_seq]

lemma fabric_refold (n : ℕ) (a : F.A (X × X)) :
    (fabric F n a).Hop (fabric F (n+1) (Arena.refold n a)) (.refl _) :=
  hop_zip F _ _ (Nat.zero_le _) (F.oldZip X X) Reel.strict_ok (F.R.embed_refold n a)
    (fun _ => by focus_hatch; hatch!; intros; rfl)

lemma ice_refold [F.Admit Q] [F.Admit (Q × Q)] (n : ℕ) (u : ℝ) :
    (quantumPanel F n (Q × Q) u).Hop (quantumPanel F (n+1) Q u) (.refl _) := by
  refine hop_zip F _ _ (Nat.zero_le _) (F.freshZip Q Q) Reel.strict_ok ?_
    (fun _ => by focus_hatch; hatch!; intros; rfl)
  change F.tile Q u u =
    Reel.emit (Nat.zero_le n) (run (invG (F.freshZip Q Q)) (F.tile (Q × Q) u u))
  rw [← F.zip_tile,run_inv]
  exact ((F.paint_tile Q n u u).emit_dup _).symm

end

lemma charge_refold [Finite Q] [Nonempty Q] [F.Admit Q] [F.Admit (Q × Q)]
    (u : ℝ) (n : ℕ) (a : F.A (X × X)) (p : X → Q → ℂ) :
    charge F u (Arena.refold n a) p =
      charge F u a (fun x (q : Q × Q) => p x.1 q.1 + p x.2 q.2) / √2 :=
  records F (n+1) u _ _ ((record F n u a _).hop
    ((fabric_refold ..).pair (ice_refold ..)) (fun _ => rfl))

section
variable [Finite Q] [Nonempty Q] [F.Admit Q]

omit [PreservesMeans] [F.MatchedTemperature] in
lemma charge_nonneg (u : ℝ) (a : F.A X) (p : X → Q → ℂ) : 0 ≤ charge F u a p :=
  dist_nonneg

lemma charge_zero (u : ℝ) (a : F.A X) :
    charge (Q := Q) F u a (fun _ _ => 0) = 0 :=
  records F 0 _ _ _ (Stamp.zero _)

lemma charge_neg (u : ℝ) (a : F.A X) (p : X → Q → ℂ) :
    charge F u a (fun x q => -p x q) = charge F u a p := by
  rw [charge_zero_stage,charge_zero_stage, ← Cart.fee_inv (lens_usable F 0 p)]
  apply congrArg
  rw [choir,choir,← map_inv]
  apply congrArg
  funext
  simp only [mul_neg, Pi.inv_apply]
  exact wave_neg _

lemma charge_add (u : ℝ) (a : F.A X) (p v : X → Q → ℂ) :
    charge F u a (fun x q => p x q + v x q) ≤ charge F u a p + charge F u a v := by
  rw [charge_zero_stage,charge_zero_stage,charge_zero_stage]
  refine le_trans ?_ (Cart.Deal.mul ⟨lens_usable F 0 p,le_rfl⟩
    ⟨lens_usable F 0 v,le_rfl⟩).le
  apply le_of_eq
  apply congrArg
  rw [choir,choir,choir,← map_mul]
  apply congrArg
  funext
  simp only [mul_add, Pi.mul_apply]
  exact wave_add _ _

section
omit [PreservesMeans] [F.MatchedTemperature]

lemma charge_periodic (u : ℝ) (a : F.A X) (p v : X → Q → ℂ)
    (h : ∀ x q, Complex.exp (F.k * p x q) = Complex.exp (F.k * v x q)) :
    charge F u a p = charge F u a v := by
  rw [charge_zero_stage,charge_zero_stage]
  apply congrArg
  rw [choir,choir]
  apply congrArg
  funext
  apply Units.ext
  simp only [wave_val,h]

variable (Q) in
lemma dist_seat (u : ℝ) (a b : F.A X) :
    dist (seat F a Q u) (seat F b Q u) = dist a b :=
  (dist_pack_right ..).trans (F.R.dist_embed a b)

lemma charge_lip (u : ℝ) (a b : F.A X) (p : X → Q → ℂ) :
    charge F u a p ≤ charge F u b p + 2 * dist a b := by
  rw [charge_zero_stage,charge_zero_stage]
  unfold Cart.fee
  apply (dist_triangle4 _ ((lens F 0 X Q).act (choir F X Q 0 p) (seat F b Q u))
    (seat F b Q u) _).trans
  rw [Cart.dist_act,dist_seat,dist_seat,dist_comm b,two_mul]
  rw [add_comm (dist a b), add_assoc]

variable (Q) in
lemma tile_chord {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) (t : I) :
    chord (F.tile Q a b) (F.tile Q c d) t =
      F.tile Q ((1-t)*a+t*c) ((1-t)*b+t*d) :=
  ((F.paint_tile Q 0 a b).chord (F.paint_tile ..) tendsto_const_nhds).eq (F.paint_tile ..)
    (.of_forall fun _ => bulb_chord (F.warm_page 0 Q) h k t)

variable (Q) in
lemma chord_seat (a b : F.A X) (u v : ℝ) (t : I) :
    chord (seat F a Q u) (seat F b Q v) t = seat F (chord a b t) Q ((1-t)*u+t*v) := by
  unfold seat frost
  rw [chord_pack,tile_chord F Q le_rfl le_rfl,F.R.isometry_embed.map_chord]

lemma charge_chord (u v : ℝ) (a b : F.A X) (p : X → Q → ℂ) (t : I) :
    charge F ((1-t)*u+t*v) (chord a b t) p ≤
      (1-t) * charge F u a p + t * charge F v b p := by
  simp only [charge_zero_stage,Cart.fee]
  have i : Isometry ((lens F 0 X Q).act (choir F X Q 0 p)) :=
    Isometry.of_dist_eq (Cart.dist_act _)
  rw [← chord_seat,i.map_chord]
  exact dist_chord_le ..

open MeasureTheory

-- Pack with constant loop (same elementary observation as StateCross.wMap_right).
variable (X Q) in
lemma wMap_seat (u : ℝ) : WMap (fun a : F.A X => seat F a Q u) where
  continuous := (Isometry.of_dist_eq (dist_seat F Q u)).continuous
  map a b h := by
    let v : C(Circle, F.room (F.old X)) :=
      ⟨_, F.R.wMap_embed.continuous.comp a.continuous⟩
    rw [seat,F.R.wMap_embed.map a v (fun _ => rfl), ← wCenter_const (frost F Q u)]
    have pack : WMap₂ (fun (x : F.room (F.old X)) (y : F.room (F.fresh Q)) => x ⊠ y) :=
      @PreservesInterpolation.wMap_pack _ inferInstance F.room inferInstance (fun _ => inferInstance)
        (fun _ => inferInstance) inferInstance _ _
    apply pack.map
    intro z
    exact h z

omit [OriginalSpaceLaws] [Digit] in
private lemma compared {U V : Type*} [MetricSpace U] [MetricSpace V] [WSpace U] [WSpace V]
    {g h : U → V} (wg : WMap g) (wh : WMap h) (a : C(Circle,U)) :
    dist (g (wCenter a)) (h (wCenter a)) ≤ ∫ z, dist (g (a z)) (h (a z)) ∂OAI.Analysis.Harmonic.circleMeasure := by
  let b : C(Circle,V) := ⟨_, wg.continuous.comp a.continuous⟩
  let d : C(Circle,V) := ⟨_, wh.continuous.comp a.continuous⟩
  rw [wg.map a b (fun _ => rfl), wh.map a d (fun _ => rfl)]
  exact dist_wCenter_le ..

lemma charge_center (u : ℝ) (a : C(Circle, F.A X)) (p : X → Q → ℂ) :
    charge F u (wCenter a) p ≤ ∫ z, charge F u (a z) p ∂OAI.Analysis.Harmonic.circleMeasure := by
  have m := wMap_seat F X Q u
  have w : WMap ((lens F 0 X Q).act (choir F X Q 0 p)) := Reel.wMap_perform ..
  simp only [charge_zero_stage,Cart.fee]
  simpa only [Function.comp_apply] using compared (w.comp m) m a

end
end
end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
