/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PatternWhirr
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.RankCircuits.Spectral.ReelPencil

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I J C : NSA.Obj.{0}} {m : ℕˢ}
variable {c : ToneSpace z.E ⟶ᵢ C} {h : Book z.E J} {x : Book z.E I}
  {u : IPred (IPred I)} {e : Ink z.E I J} {w : Weight I}
  {P Q : z.Z.Pt}

/-- Exact offset data for multi-affine transmission. -/
structure Imprint (c : ToneSpace z.E ⟶ᵢ C) (h : Book z.E J) (x : Book z.E I)
    (w : Weight I) (τ : topS.R) (P Q : z.Z.Pt) : Prop where
  small : alto.Small I
  size : topS.Small J
  nonneg : 0 ≤ τ
  front : z.Mellow c P
  back : z.Mellow c Q
  high : ∀ j, z.Transmits (h j) P Q
  low : ∀ i, z.Transmits (x i) P (P.shift (topS.res (w i) * τ))
  also : ∀ i, z.Transmits (x i) Q (Q.shift (topS.res (w i) * τ))

namespace Imprint

variable {z} {τ : topS.R}
variable (s : z.Imprint c h x w τ P Q)

include s

theorem cheap : CheapBook x := fun i => (s.low i).soft

theorem portable : Portable h :=
  ⟨s.size.mono (by trop), fun j => (s.high j).soft⟩

open IPred

private theorem pencil (M : heightS.Mod m) (r : IPred I) (i) (hi : i ∉ r)
    (p : Tab I m) (hw : SoftInk e) :
    Pt.Reel.Pencil τ P Q
      (fun n => z.whirr (sing c h (mix x (plus i r) p) (slice w u (plus i r) n) e))
      (fun j n => z.whirr (sing c h (mix x r (set p i j)) (slice w u r n) e))
      (fun n => z.whirr (sing c h (light x r p i) (slice w (through i u) r n) e))
      (z.whirr (x i)) (w i) := by
  have sm := s.small
  have := sm.finite
  have := s.size.finite
  have sf (j) (v) : Soft (sing c h (mix x r (set p i j)) v e) :=
    soft_sing c v s.portable s.small (cheap_mix s.cheap M _ _) hw
  have df (v) : Soft (sing c h (light x r p i) v e) :=
    soft_sing c v s.portable s.small (cheap_light s.cheap M _ _ _) hw
  refine ⟨by legal,by legal,by legal,(s.low i).entry,(s.also i).entry,
    fun j n => z.whirr_comm (s.cheap i) (sf _ _),fun j k ne => ?_,fun j => ?_⟩
  · have a := s.front.untune M j k
    exact ⟨_, ⟨a.entry,(s.back.untune M j k).entry,fun l n => z.whirr_comm a.soft (sf _ _)⟩,
      fun n => z.untune M ne (sf _ _) (sf _ _) _ (tilted c h x u e w r i hi p n j k)⟩
  · have a := s.front.tap_in M j
    exact ⟨_, ⟨a.entry,(s.back.tap_in M j).entry,fun l n => z.whirr_comm a.soft (sf _ _)⟩,
      fun n => z.whirr_step (sf _ _) (df _) (df _) (s.cheap i) a.soft
        (stepped c h x u e w r i hi p n j)⟩

/-- Transmit one weight component at its offset.
Weights for low variables encode offsets; high part uses
no weight (offset 0); think one high term per monomial
in a couple of high variables. -/
theorem fires (hw : SoftInk e) (k : ℕˢ) (M : topS.Mod k) :
    z.Transmits (sing c h x (slice w u fullP k) e) P
      (Q.shift (topS.res k * τ)) := by
  have sm := s.small
  have := sm.mono (show alto ≤ topS from by trop)
  have := ipred_small sm
  have := s.size
  let m := hcard I + 3
  have fm : (m : ℝˢ) = hcard I + 3 := by unfold m; standardize; simp
  have c0 : 0 ≤ (hcard I : ℝˢ) := by standardize; positivity
  have am : alto.Mod m := by trop [sm.mod]
  have hm : heightS.Mod m := by trop
  have := small_tab sm am
  have aa : topS.Small (HFin m) := Scale.small_hFin (by trop)
  have nn : Nonempty (HFin m) := by unfold m; standardize; exact ⟨⟨0,by simp⟩⟩
  have aa' : topS.Small (HFin (k+1)) := Scale.small_hFin (by push_cast; trop)
  have := aa'.mono z.Z.le
  have : Nonempty (HFin (k+1)) := by standardize; exact ⟨⟨0,by omega⟩⟩
  let p0 : Tab I m := iconst I nn.some
  refine ⟨soft_sing c _ s.portable sm s.cheap hw,?_⟩
  rw [← mix_full x p0]
  refine Pt.reel_ignite (n:=k+1) (I:=I) (J:=HFin m)
    (by rw [hcard_hFin]; xrtrop +cash [sm.mod])
    (by rw [hcard_hFin]; xrtrop +cash [sm.mod])
    s.nonneg
    (fun r p n => z.whirr (sing c h (mix x r p) (slice w u r n) e))
    ?_ (fun r i hi p => ⟨set p i,_,_,_, s.pencil hm r i hi p hw⟩)
    p0 (by legal) k (by standardize; omega)
  intro p n
  have pn : 0 ≤ (n : ℝˢ) := by standardize; positivity
  have nb : 0 ≤ topS.res n := by
    by_cases m : topS.Mod n
    · rtrop
    simp [Scale.res,m]
  exact (s.front.start sm hm s.high s.cheap p hw _).entry.right
    ((Pt.shift_zero Q).ge.trans (Pt.shift_mono le_rfl (mul_nonneg nb s.nonneg)))

/-- Write a target from framed pages; the largest allowed total weight
is a valid transmission offset (in units of τ). -/
theorem reach {v : Line z.E} (a : Written (score c h x u) v)
    (D : ℕˢ) (bd : ∀ r, r ∈ u → accent w fullP r ≤ D) (M : topS.Mod D) :
    z.Transmits v P (Q.shift (topS.res D * τ)) := by
  have := s.small.finite
  have := s.size.finite
  have : topS.Small (HFin (D+1)) := Scale.small_hFin (by push_cast; trop)
  have bd' (r) (m : r ∈ u) : accent w fullP r < D+1 := by
    have := bd r m
    standardize with this; omega
  obtain ⟨e,g,rfl⟩ := a
  change z.Transmits (sing c h x u e) _ _
  rw [recombine _ _ _ _ _ _ _ _ bd']
  apply Transmits.chant
  intro i
  rw [show (opack fun j : HFin (D+1) => sing c h x (slice w u fullP (hval j)) e) i =
    sing c h x (slice w u fullP (hval i)) e by standardize; rfl]
  have b : 0 ≤ (hval i : ℝˢ) ∧ (hval i : ℝˢ) ≤ D := by
    standardize
    exact ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
  exact (s.fires g (hval i) (by trop)).mono le_rfl
    (Pt.shift_mono le_rfl (mul_le_mul_of_nonneg_right (by rtrop) s.nonneg))

end Imprint

end OAI.NumberTheory.RankCircuits.Archive
