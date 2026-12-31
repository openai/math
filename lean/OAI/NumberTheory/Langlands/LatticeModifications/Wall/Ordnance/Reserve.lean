module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WardenFlash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-!
# Supplying a physical reserve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open Campaign Sampling AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Ordnance S}
  {X : A.Rig} {C : Scene S F} {t : unitBall F.K}
  (h : A.Active C t) (k : X.M.Calibrated X.r t C)
  (H : X.farm.Crop) (wt : PlaqueRoot A.D.plaques → ℝ)

local notation "prices" => X.M.post X.r t C
local notation "accepts" => X.M.accepts X.r t C
local notation "lines" => EPicR X.farm.special.gd
local notation "vlines" => VDivR X.farm.param

/-- Selected budget, in unnormalized units. -/
def tab (d : vlines) (J : lines) : ℝ :=
  S.dim.factorial * (∑ i,
    if 0 < (H.row i).eval d then H.load J i else 0)

/-- Mild on rows selected by positive d. -/
def due (d : vlines) (J : lines) : Prop :=
  ∀ i, 0 < (H.row i).eval d → Farm.Mild (H.row i) J

def Reserves : Prop :=
  ∀ (d : vlines) (m : ℝ), 0 < m →
    ∃ (s : X.farm.special.gd.Pixel) (Z : Set (X.M.space F.ring)),
      (∀ a (f : C.Framed), m < prices d a f.strings → (h.play X k).pt a f 0 ∈ Z) ∧
      (∃ B, EPicR.pull s.map B ∈ s.gd.positive) ∧
      (∀ J, due H d J → EPicR.pull s.map J ∈ s.gd.weak) ∧
      (∀ J, EPicR.pull s.map J ∈ s.gd.positive →
        (shop (h.play X k) (X.fees C t) s Z (EPicR.pull s.map J)).OpenForSale
          (VG F.K) wt S.dim (tab H d J))

structure Keeper : Prop where
  honest : H.Honest
  dim : H.dim = S.dim
  positive : ∃ J, J ∈ X.farm.special.gd.positive
  regular : ∀ d, ∃ c, Sticker.Regular (prices d) C.ball c
  booklet : ∀ d s x c, 0 < c → VG F.K c → C.Booklet (C.ball x c) (prices d s)
  reserves : Reserves h k H wt

lemma tab_top (J) : tab H (VDivR.scalar _) J = S.dim.factorial * H.gross J := by
  simp [tab,Farm.Crop.gross]

private lemma continuous_mix (hon : H.Honest) (J B : lines) (n : ℕ) (i) :
    ∀ ls, Continuous (fun x : ℝ =>
      H.mass (List.replicate n (J+x • B) ++ ls) i) := by
  induction n with
  | zero => intro ls; simp only [List.replicate_zero]; exact continuous_const
  | succ n ih =>
    intro ls
    simp only [List.replicate_succ, List.cons_append, hon.cup_add, hon.cup_smul]
    have aux (L) : Continuous (fun x : ℝ =>
        H.mass (L :: (List.replicate n (J+x • B) ++ ls)) i) :=
      (ih (L :: ls)).congr fun _ => hon.cup_perm List.perm_middle _
    exact (aux J).add (continuous_id'.mul (aux B))

lemma tab_continuous (hon : H.Honest) (d) (J B : lines) :
    Continuous (fun x : ℝ => tab H d (J+x • B)) := by
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  split
  · simpa only [Farm.Crop.load,List.append_nil] using continuous_mix H hon J B H.dim i []
  · exact continuous_const

namespace Keeper

open LinearAlgebra.Langlands
open Filter _root_.Topology
variable {h k H wt} (g : Keeper h k H wt)

private lemma pad {T : Booth A.D.plaques C.Strings} {a b : ℝ}
    (sold : T.OpenForSale (VG F.K) wt S.dim a) (le : a ≤ b) :
    T.OpenForSale (VG F.K) wt S.dim b := by
  intro ξ hξ ε hε c₀
  obtain ⟨c,d,hc,hcd,vc,vd,t,ht⟩ := sold ξ hξ ε hε c₀
  refine ⟨c,d,hc,hcd,vc,vd,t,ht.mono ?_⟩
  rintro j ⟨L,p,q,s⟩
  exact ⟨L,p,q.trans (mul_le_mul_of_nonneg_left le (by positivity)),s⟩

include g

lemma buy {d : vlines} {J : lines} (ok : due H d J)
    {m ε : ℝ} (hm : 0 < m) (he : 0 < ε) :
    ∃ (s : X.farm.special.gd.Pixel) (Z : Set (X.M.space F.ring))
      (L : EPicR s.gd),
      (shop (h.play X k) (X.fees C t) s Z L).OpenForSale
        (VG F.K) wt S.dim (tab H d J + ε) ∧
      (∀ a (f : C.Framed), m < prices d a f.strings → (h.play X k).pt a f 0 ∈ Z) ∧
      ∀ (r : ℝ) N, 0 < r → due H d (r • J - N) →
        r • L - EPicR.pull s.map N ∈ s.gd.weak := by
  obtain ⟨s,Z,loc,⟨B,pos⟩,weak,sold⟩ := g.reserves d m hm
  obtain ⟨x,hx,b⟩ : ∃ x : ℝ, 0 < x ∧ tab H d (J+x • B) < tab H d J + ε := by
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    exact Eventually.and self_mem_nhdsWithin
      ((tab_continuous H g.honest d J B).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa using he)))
  have ux : x • EPicR.pull s.map B ∈ s.gd.positive := s.gd.positive.smul_mem hx pos
  refine ⟨_,_,_,pad (sold _ ?_) b.le, loc, ?_⟩
  · rw [map_add,map_smul,add_comm]
    exact PointedCone.add_mem_algInterior ux (weak _ ok)
  intro r N hr due'
  rw [map_add,map_smul,smul_add, add_sub_right_comm, ← map_smul, ← map_sub]
  exact add_mem (weak _ due') (s.gd.weak.smul_mem hr.le (s.gd.positive_weak ux))

omit g in
lemma due_top {J : lines} (w : J ∈ X.farm.special.gd.weak) (d) : due H d J :=
  fun _ _ => Farm.mild_of_weak w _

lemma buy_all {J : lines} (w : J ∈ X.farm.special.gd.weak)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (s : X.farm.special.gd.Pixel) (Z : Set (X.M.space F.ring))
      (L : EPicR s.gd),
      (shop (h.play X k) (X.fees C t) s Z L).OpenForSale
        (VG F.K) wt S.dim (S.dim.factorial * H.gross J + ε) ∧
      (∀ a (f : C.Framed), (h.play X k).pt a f 0 ∈ Z) ∧
      ∀ (r : ℝ) N, 0 < r → r • J - N ∈ X.farm.special.gd.weak →
        r • L - EPicR.pull s.map N ∈ s.gd.weak := by
  rw [← tab_top]
  obtain ⟨m,hm,b⟩ := exists_between A.positive
  obtain ⟨s,Z,L,sold,loc,cost⟩ := g.buy (due_top w (VDivR.scalar _)) hm he
  refine ⟨s,Z,L,sold,fun a f => loc a f ?_,fun _ _ hr hw =>
    cost _ _ hr (due_top hw _)⟩
  obtain ⟨t,p⟩ := k.post a f.strings
  rw [p,h.depth]
  simpa using b

lemma bounded (d) : Sticker.Bounded (prices d) := (g.regular d).choose_spec.bounded

omit g in
lemma coin (h : A.Active C t) (k : X.M.Calibrated X.r t C) (v : ℝ) :
    ∃ d, X.farm.cl d = 0 ∧ prices d = fun _ _ => v := by
  refine ⟨(v / A.depth) • VDivR.scalar _, by simp, ?_⟩
  funext a x
  obtain ⟨p,e⟩ := k.post a x
  rw [e,h.depth]
  simp [mul_div_cancel₀ _ A.positive.ne']

lemma all_sale {J : lines} (w : J ∈ X.farm.special.gd.weak)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T : Booth A.D.plaques C.Strings, T.ball = C.ball ∧
      T.OpenForSale (VG F.K) wt S.dim (S.dim.factorial * H.gross J + ε) ∧
      ∀ (L : lines) l, accepts L l → ∀ d e, ∀ r : ℝ, 0 < r →
        r • J - (L - X.farm.cl d) ∈ X.farm.special.gd.weak →
        l.Flashes T (prices d) (prices e) r := by
  obtain ⟨s,Z,J',sold,loc,cost⟩ := g.buy_all w he
  refine ⟨_,rfl,sold,?_⟩
  intro L l ok d e r hr hw
  exact flashes ok (g.bounded d) (fun a f _ => loc a f) hr (cost _ _ hr hw)

lemma long_sale {J : lines} (w : J ∈ X.farm.special.gd.weak)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T : Booth A.D.plaques C.Strings, T.ball = C.ball ∧
      T.OpenForSale (VG F.K) wt S.dim (S.dim.factorial * H.gross J + ε) ∧
      ∀ (L : lines) l, accepts L l → J - L ∈ X.farm.special.gd.weak →
        ∃ ξ > 0, ∀ U : ℝ, ∃ K : ℝ, U < K ∧
          l.Shot T (fun _ _ => K) (fun _ _ => 0) 1 1 ξ 0 := by
  obtain ⟨s,Z,J',sold,loc,cost⟩ := g.buy_all w he
  refine ⟨_,rfl,sold,?_⟩
  intro L l ok hw
  refine ⟨1/2/1, by norm_num, fun U => ?_⟩
  obtain ⟨K,b⟩ := exists_gt U
  refine ⟨K,b,?_⟩
  obtain ⟨d,e,p⟩ := coin h k K
  rw [← p]
  exact shot ok (g.bounded d) (fun a f _ => loc a f) one_pos
    (cost _ _ one_pos (by rwa [one_smul,e,sub_zero])) one_pos (by norm_num)

lemma sel_sale {L : lines} {l} (ok : accepts L l) (d e J)
    (eligible : ∀ i, (H.row i).eval e < (H.row i).eval d →
      Farm.Mild (H.row i) J ∧ Farm.Mild (H.row i) (J - (L - X.farm.cl d)))
    {m ε : ℝ} (hm : 0 < m) (he : 0 < ε) :
    ∃ T : Booth A.D.plaques C.Strings, T.ball = C.ball ∧
      T.OpenForSale (VG F.K) wt S.dim
        (S.dim.factorial * (∑ i,
          if (H.row i).eval e < (H.row i).eval d then H.load J i else 0) + ε) ∧
      l.Flashes T (fun a x => prices d a x - m) (prices e) 1 := by
  have pair : due H (d-e) J ∧ due H (d-e) (J - (L - X.farm.cl d)) := by
    simp only [due,map_sub,sub_pos]
    exact ⟨fun i hi => (eligible i hi).1,fun i hi => (eligible i hi).2⟩
  obtain ⟨s,Z,J',sold,loc,cost⟩ := g.buy pair.1 hm he
  simp only [tab,map_sub,sub_pos] at sold
  refine ⟨_,rfl,sold,?_⟩
  obtain ⟨c,u,p⟩ := coin h k m
  have eq : prices (d-c) = fun a x => prices d a x - m := by
    rw [map_sub,p]
    rfl
  rw [← eq]
  refine flashes ok (g.bounded _) ?_ one_pos (cost _ _ one_pos ?_)
  · rw [eq]
    intro a f b
    apply loc
    rw [map_sub]
    exact lt_sub_comm.mp b
  · rw [one_smul,map_sub,u,sub_zero]
    exact pair.2

end Keeper
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
