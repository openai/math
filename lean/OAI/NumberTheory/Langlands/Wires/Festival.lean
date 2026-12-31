module

public import OAI.NumberTheory.Langlands.Wires.Restrict
import OAI.NumberTheory.Langlands.Wires.Subsystem.Display
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.H

/-!
# Restriction of wires along allowed cuts
-/

noncomputable section

/-!
## Allowed depth cuts; K-conditions
-/

namespace OAI.NumberTheory.Langlands.Wires.Subsystem

open scoped Ac
universe u v

section
variable {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F}
variable {X Y Z : N} {d e : ℝ}

open Depths

theorem pigmentD (hc : s.Compatible) (t d) (X : N) :
    s.Tint (D t (s.dab d X)) := by
  rcases le_total t d with h | h
  · have e : D t (s.dab d X) = (s.drip h X).pull ⊥ := by
      rw [Mor.pull_bot]
      exact (W.down_ker h (F X)).symm
    rw [e,Tint.wider hc]; exact Tint.bot
  · have hk : Killed d (s.dab d X) := W.killed_eval d (F X)
    rw [(hk.mono h).D_eq]
    exact Tint.bot

theorem pigmentK (hc : s.Compatible) (t d) (X : N) :
    s.Tint (K t (s.dab d X)) := by
  have e : K t (s.dab d X) = D (d-t) (s.dab d X) := W.K_eval d (F X) t
  rw [e]
  exact pigmentD hc _ _ _

omit [Measured C] in
private theorem pullback {x y : C} (R : Sb x) {f : Mor x y} (h : f.ker = R) (t) :
    R.proj.pull (K t R.quot) = f.pull (K t y) := by
  let g := R.desc f h.ge
  have e : R.proj ≫ₐ g = f := R.proj_desc ..
  have hg : g.Monic := by
    rw [Mor.monic_iff_ker]
    apply R.proj_epic.pull_injective
    rw [← Mor.ker_seq,e,h,Mor.pull_bot,Sb.ker_proj]
  rw [← pull_K t hg, ← Mor.seq_pull,e]

theorem pigmentEmbeds (hc : s.Compatible) (he : s.Embeds) : s.ContainsK := by
  intro X d R h t
  obtain ⟨Y,g,hg,e⟩ := he R h
  rw [pullback R e]
  have hm : s.Hue (d := d) (X := X) (Y := Y) g := hg
  exact hm.pull (pigmentK hc _ _ _)

namespace Plaque

variable [Equipped s] (A : s.Plaque)

theorem pigment_D (t) : A.Has (D t A.body) := by
  rw [Has,← push_D t A.onto,Mor.pull_push]
  exact (s.allowed A.span).sup (X := A.wire)
    (pigmentD Equipped.toEnough.compat t A.span A.wire) A.ground

theorem pigment_K (t) : A.Has (K t A.body) := by
  rw [Has,← pullback A.base.ker rfl]
  exact (Equipped.toEnough (s := s)).containsK (d := A.span) (X := A.wire) _ A.ground t

end Plaque

end

variable {N M C : Ac.{u}} [Abel C] [Measured C] [TauDepth C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F}

theorem pigmentCentral (hc : s.Central) : s.ContainsK := by
  intro X d R h t
  have hm : s.Hue (tau t (s.dab d X)) := hc t X d
  rw [← TauDepth.tau_ker,← Mor.ker_seq,← Tau.tau_nat,Mor.ker_seq,Sb.ker_proj]
  exact hm.pull h

end OAI.NumberTheory.Langlands.Wires.Subsystem

/-!
## Depths and profile computed by display
-/

namespace OAI.NumberTheory.Langlands.Wires.Subsystem

open scoped Ac
universe u v

variable {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F} [Equipped s]
variable {X Y Z : N} {d e : ℝ}

open Depths

variable (s)

def depthsD (t : ℝ) (A : s.gallery) : Sb A :=
  ((s.gallery_has_iff A _).mp ((s.emblem A).pigment_D t)).choose

def depthsK (t : ℝ) (A : s.gallery) : Sb A :=
  ((s.gallery_has_iff A _).mp ((s.emblem A).pigment_K t)).choose

theorem dd (t) (A : s.gallery) : s.showAF.sub (s.depthsD t A) = D t (s.showAF A) :=
  ((s.gallery_has_iff A _).mp ((s.emblem A).pigment_D t)).choose_spec

theorem dk (t) (A : s.gallery) : s.showAF.sub (s.depthsK t A) = K t (s.showAF A) :=
  ((s.gallery_has_iff A _).mp ((s.emblem A).pigment_K t)).choose_spec

instance : Depths s.gallery where
  D := s.depthsD
  K := s.depthsK
  D_nonpos ht A := s.show_faithful.sub_injective (by rw [dd,D_nonpos ht,AF.sub_top])
  D_add {a b} ha hb A := by
    apply s.show_faithful.sub_injective
    rw [dd,D_add ha hb,s.show_exact.sub_push,dd,
      ← dd s b A, ← s.showAF.objComp_incl, Mor.seq_push, push_D _ (AF.objComp_epic _ _)]
  push_D_le t _ _ f := by
    rw [← s.show_faithful.sub_le_sub,s.show_exact.sub_push,dd,dd]
    exact push_D_le t _
  le_push_D t _ _ _ hf := by
    rw [← s.show_faithful.sub_le_sub,s.show_exact.sub_push,dd,dd]
    exact le_push_D t (s.show_exact.map_epic hf)
  le_K_iff t _ S := by
    rw [← s.show_faithful.sub_le_sub,dk,le_K_iff,← s.show_faithful.sub_inj,dd,AF.sub_bot]
    let i := (s.show_exact.leftExact.objComp_isIso S).iso
    exact ⟨fun h => Killed.iso h i.symm,fun h => Killed.iso h i⟩

theorem show_D (t) (A : s.gallery) : s.showAF.sub (D t A) = D t (s.showAF A) := s.dd t A

theorem show_K (t) (A : s.gallery) : s.showAF.sub (K t A) = K t (s.showAF A) := s.dk t A

instance : Measured s.gallery where
  len := (len C).precomp s.show_exact
  faithful A h := s.show_faithful (by rw [AF.map_aid,AF.map_zero]; exact len_faithful C _ h)

theorem show_len (A : s.gallery) : len C (s.showAF A) = len s.gallery A := rfl

theorem show_sb {A : s.gallery} (R : Sb A) :
    (len C).sb (s.showAF.sub R) = (len s.gallery).sb R :=
  ((len C).precomp_sb s.show_exact R).symm

theorem show_h (t) (A : s.gallery) : (len C).h (s.showAF A) t = (len s.gallery).h A t := by
  change len C (D t (s.showAF A)).quot = len C (s.showAF (D t A).quot)
  rw [← s.show_D]
  exact (len C).iso (s.show_exact.rightExact.quotComp_isIso _).iso

theorem gallery_balanced : (len s.gallery).Balanced where
  sb_K A t := by
    rw [← s.show_sb,s.show_K,← s.show_h]
    have := W.balanced
    exact Length.Balanced.sb_K _ _

theorem show_profile (t) (A : s.gallery) :
    (len C).profile (s.showAF A) t = (len s.gallery).profile A t := by
  simp only [Length.profile,s.show_h]


private theorem isoProfile {a b : C} (i : IsoA a b) (t) :
    (len C).profile a t = (len C).profile b t := by
  simp only [Length.profile,(len C).h_iso i]

theorem show_obj (t) {A : s.gallery} (R : Sb A) :
    (len C).profile (s.showAF.sub R).obj t = (len s.gallery).profile R.obj t := by
  rw [← s.show_profile]
  exact isoProfile (s.show_exact.leftExact.objComp_isIso R).iso.symm t

theorem show_quot (t) {A : s.gallery} (R : Sb A) :
    (len C).profile (s.showAF.sub R).quot t = (len s.gallery).profile R.quot t := by
  rw [← s.show_profile]
  exact isoProfile (s.show_exact.rightExact.quotComp_isIso R).iso t

theorem show_qLinear [QLinear C] : QLinear s.gallery where
  isIso_nsmul_aid A n hn := by
    apply s.show_faithful.of_map_isIso
    change (s.showAF.mapHom A A (n • aid A)).IsIso
    rw [map_nsmul]
    change (n • s.showAF.map (aid A)).IsIso
    rw [AF.map_aid]
    exact QLinear.isIso_nsmul_aid _ _ hn

theorem show_reduced (t) {A B : s.gallery} (R : Sb B) (f : Mor A B) :
    (len C).profile (s.showAF.map f ≫ₐ (s.showAF.sub R).proj).range.obj t =
      (len s.gallery).profile (f ≫ₐ R.proj).range.obj t := by
  rw [← isoProfile (Mor.quotKerIsoRange _),
      ← isoProfile (f ≫ₐ R.proj).quotKerIsoRange,
      Mor.ker_seq,Mor.ker_seq,Sb.ker_proj,Sb.ker_proj,← s.show_exact.sub_pull,s.show_quot]

end OAI.NumberTheory.Langlands.Wires.Subsystem

/-!
## Placing an adequate subsystem
-/

namespace OAI.NumberTheory.Langlands.Wires.Subsystem

open scoped Ac
universe u v

variable {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F} [Equipped s]
variable {X Y Z : N} {d e : ℝ}

variable (s)

def shorten (h : d ≤ e) (X : N) : Mor (s.hang e X) (s.hang d X) :=
  ⟨s.drip h X,Plaque.gild_drip h X⟩

/-- The wires on the restricted category. -/
def ropes : Wires N s.gallery where
  rank X := W.rank (F X)
  eval := s.hang
  down := s.shorten
  down_refl d X := Subtype.ext (s.drip_refl d X)
  down_seq h k X := Subtype.ext (s.drip_seq h k X)
  down_nat h _ _ f := Subtype.ext (s.drip_nat h f)
  down_epic h X := s.drip_epic h X
  down_ker h X := s.show_faithful.sub_injective (by
    rw [s.show_D,s.show_exact.sub_ker]
    exact W.down_ker h (F X))
  len_eval d X := W.len_eval d (F X)
  balanced := s.gallery_balanced

theorem cut_display (p : Sb (W.eval d (F X))) :
    s.Mem p ↔ ∃ q : Sb (s.ropes.eval d X), s.showAF.sub q = p :=
  (Plaque.has_tile (s := s) (d := d) (X := X) p).symm.trans (s.gallery_has_iff (s.ropes.eval d X) p)

theorem arrow_display (g : Mor (W.eval d (F X)) (W.eval d (F Y))) :
    s.Arr g ↔ ∃ f : Mor (s.ropes.eval d X) (s.ropes.eval d Y), s.showAF.map f = g := by
  change s.Hue (d := d) (X := X) (Y := Y) g ↔ _
  erw [← Plaque.gild_tile]
  constructor
  · intro h; exact ⟨⟨g,h⟩,rfl⟩
  · rintro ⟨f,rfl⟩; exact f.2

def posterMap : s.ropes.MatMap W F where
  app a := W.mkMat (fun d => s.showAF.map (s.ropes.coeff a d))
    (fun _ _ h => congrArg s.showAF.map (s.ropes.coeff_down a h))
  app_wire _ := W.coeff_ext fun _ => rfl
  app_seq _ _ := W.coeff_ext fun _ => rfl
  app_add _ _ := W.coeff_ext fun _ => rfl

theorem through_display (g : W.Mat (F X) (F Y)) :
    s.Through g ↔ ∃ f : s.ropes.Mat X Y, s.posterMap.app f = g := by
  constructor
  · intro h
    choose a ha using fun d => (s.arrow_display (W.coeff g d)).mp (h d)
    have hh : s.ropes.Compatible a := by
      intro d e he
      apply s.show_faithful
      rw [AF.map_seq,AF.map_seq,ha,ha]
      exact W.coeff_down g he
    exact ⟨s.ropes.mkMat a hh,W.coeff_ext ha⟩
  · rintro ⟨f,rfl⟩ d
    exact (s.arrow_display _).mpr ⟨s.ropes.coeff f d,rfl⟩

theorem poster_injective : Function.Injective (s.posterMap.app (X := X) (Y := Y)) :=
  fun _ _ h => s.ropes.coeff_ext fun d =>
    s.show_faithful (congrArg (W.coeff · d) h)

theorem gallery_scales : s.posterMap.Scales 1 := by
  intro d X Y a
  rw [mul_one,Length.rk,Length.rk,← s.show_sb,s.show_exact.sub_range]
  rfl

def exhibition : s.posterMap.Extension where
  fn := s.showAF
  e _ _ := IsoA.refl _
  coeff d _ _ a := (Mor.seq_aid (s.showAF.map (s.ropes.coeff a d))).trans (Mor.aid_seq _).symm
  down h X := (Mor.seq_aid (s.showAF.map (s.ropes.down h X))).trans (Mor.aid_seq _).symm
  exact := s.show_exact

theorem exhibit_cut (q : Sb (s.ropes.eval d X)) :
    s.exhibition.sub q = s.showAF.sub q :=
  Mor.aid_push _

theorem exhibit_arrow (f : Mor (s.ropes.eval d X) (s.ropes.eval d Y)) :
    s.exhibition.arr f = s.showAF.map f :=
  (Mor.aid_seq _).trans (Mor.seq_aid (s.showAF.map f))

theorem gallery_rich : s.ropes.Rich where
  has_rank := (Equipped.toEnough (s := s)).projects.has_rank
  cover A :=
    let a := s.emblem A
    ⟨a.span,a.wire,⟨a.base,a.gild_base⟩,a.onto⟩
  mds_sub X Y d p := by
    obtain ⟨g,hg,h⟩ := (Equipped.toEnough (s := s)).projects.mds_sub X Y d
      (fun i => s.showAF.sub (p i)) (fun i => (s.cut_display _).mpr ⟨p i,rfl⟩)
    obtain ⟨f,rfl⟩ := (s.through_display g).mp hg
    refine ⟨f,fun i t => ?_⟩
    rw [← s.show_obj, ← s.show_obj t (p i), s.show_exact.sub_push]
    exact h i t
  mds_quot X Y d p := by
    obtain ⟨g,hg,h⟩ := (Equipped.toEnough (s := s)).projects.mds_quot X Y d
      (fun i => s.showAF.sub (p i)) (fun i => (s.cut_display _).mpr ⟨p i,rfl⟩)
    obtain ⟨f,rfl⟩ := (s.through_display g).mp hg
    refine ⟨f,fun i t => ?_⟩
    rw [← s.show_reduced, ← s.show_quot]
    exact h i t

def festival : s.Placement (fun X => W.rank (F X)) where
  D := s.gallery
  wired := s.ropes
  ranked := rfl
  rich := s.gallery_rich
  mm := s.posterMap
  extn := s.exhibition
  scales := s.gallery_scales
  sub_iff {X d} p := by
    change _ ↔ ∃ q : Sb (s.ropes.eval d X), s.exhibition.sub q = p
    simp only [s.exhibit_cut]
    exact s.cut_display p
  arr_iff {X Y d} g := by
    change _ ↔ ∃ f : Mor (s.ropes.eval d X) (s.ropes.eval d Y), s.exhibition.arr f = g
    simp only [s.exhibit_arrow]
    exact s.arrow_display g
  through_iff := s.through_display
  injective := fun h => s.poster_injective h
  qlinear := s.show_qLinear

theorem gallery_placed (r : N → ℝ) (hr : ∀ X, W.rank (F X) = r X) : Nonempty (s.Placement r) :=
  funext hr ▸ ⟨s.festival⟩

end OAI.NumberTheory.Langlands.Wires.Subsystem

/-!
## Closure of restriction; scalars on an arbitrary placement
-/

namespace OAI.NumberTheory.Langlands.Wires.Fresco

open scoped Ac
universe u v

variable {N M C : Ac.{u}} [Abel C] [Measured C] [TauDepth C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F} {r : N → ℝ}
variable [ExtensionKit.{u,u}] (P : s.Placement r)

theorem faithful : P.extn.fn.Faithful := by
  rw [P.extn.exact.faithful_iff]
  intro x hx
  have h := (len C).isZero hx
  rw [P.extn.len_fn P.scales,mul_one] at h
  exact len_faithful P.D x h

omit [ExtensionKit] in
theorem arr (t d) (X : N) (a : Mor (P.wires.eval d X) (P.wires.eval d X)) :
    P.extn.arr a = tau t _ ↔ P.extn.fn.map a = tau t _ := by
  rw [← (P.extn.e d X).hom_epic.cancel, MatMap.Extension.arr,
    IsoA.hom_inv_seq, ← Tau.tau_nat, (P.extn.e d X).hom_monic.cancel]

theorem lift (hc : s.Central) (t) (x : P.D) :
    ∃ a : Mor x x, P.extn.fn.map a = tau t _ := by
  obtain ⟨d,X,p,hp⟩ := Rich.cover (W := P.wires) x
  obtain ⟨b,hb⟩ := (P.arr_iff _).mp (hc t X d)
  rw [arr] at hb
  have h : P.extn.fn.map (b ≫ₐ p) = P.extn.fn.map p ≫ₐ tau t _ := by
    rw [AF.map_seq,hb,Tau.tau_nat]
  have hk : p.ker ≤ (b ≫ₐ p).ker := by
    rw [← (faithful P).sub_le_sub,P.extn.exact.sub_ker,P.extn.exact.sub_ker,h]
    exact Mor.ker_le_seq _ _
  obtain ⟨a,ha⟩ := hp.exists_desc _ hk
  exact ⟨a,(P.extn.exact.map_epic hp).cancel.mp (by rw [← AF.map_seq,ha,h])⟩

theorem scalars (hc : s.Central) : Nonempty P.Scalars := by
  choose f hf using lift P hc
  have nat (t) {x y} (a : Mor x y) : f t x ≫ₐ a = a ≫ₐ f t y := by
    apply faithful P
    rw [AF.map_seq,AF.map_seq,hf,hf,Tau.tau_nat]
  have range (t x) : (f t x).range = Depths.D t x := by
    apply (faithful P).sub_injective
    rw [P.extn.exact.sub_range,hf,TauDepth.tau_range,P.extn.depth]
  have ker (t x) : (f t x).ker = Depths.K t x := by
    have hk (R : Sb x) : R ≤ (f t x).ker ↔ R ≤ Depths.K t x := by
      rw [Depths.le_K_iff, ← range, ← le_bot_iff]
      conv => lhs; lhs; rw [← R.range_incl]
      rw [Mor.range_le_ker_iff, ← nat, ← Mor.range_le_ker_iff, R.incl_monic.ker]
    exact le_antisymm ((hk _).mp le_rfl) ((hk _).mpr le_rfl)
  exact ⟨{
    tau := f
    tau_nonpos ht x := faithful P (by rw [hf,Tau.tau_nonpos ht,AF.map_aid])
    tau_add ha hb x := faithful P (by rw [hf,Tau.tau_add ha hb,AF.map_seq,hf,hf])
    tau_nat := nat
    tau_range' := range
    tau_ker' := ker
    map_tau := hf
    arr_tau t X d := (arr P t d X _).mpr (hf _ _)
  }⟩

public theorem restriction : RestrictionKit.{u} where
  restrict h r hr := by
    let : Subsystem.Equipped _ := ⟨h⟩
    exact Subsystem.gallery_placed _ r hr
  containsK_of_embeds := Subsystem.pigmentEmbeds
  containsK_of_central := Subsystem.pigmentCentral
  scalars hc _ P := scalars P hc

end OAI.NumberTheory.Langlands.Wires.Fresco
