module

public import OAI.NumberTheory.Langlands.MoveArch
public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.Square
public import OAI.NumberTheory.Langlands.MotionArc.MackeyFinite

/-!
# Local Mackey with usual Weil groups
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

namespace LocalArc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K] [GenuineWeil K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {P : Prolong K ι v}
  {w : FinPlace E} {Q : Prolong K ι' w}

/-- Local Weil map times identity on SU(2). -/
abbrev weilFin (b : LocalArc P Q) :=
  (LocalWeil.map b.g b.continuous).prodMap (.id SU2)

omit [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K] [GenuineWeil K] in
lemma weilFin_congr (b : LocalArc P Q) {b' : LocalArc P Q} (h : b.g = b'.g) :
    b.weilFin = b'.weilFin := by
  unfold weilFin
  congr 2

lemma StrictFinite.genuine {b : LocalArc P Q} (hb : b.StrictFinite) (x) :
    P.genuineLocFin (b.weilFin x) = b.a.map (Q.genuineLocFin x) := by
  obtain ⟨w,x⟩ := x
  obtain ⟨z,rfl⟩ := Q.proj_surjective w
  change P.genuineLocFin (LocalWeil.map _ _ (Q.proj z),x) = _
  rw [← b.proj_mapW, P.genuineLocFin_proj, Q.genuineLocFin_proj]
  exact hb.locFin_mapFin (z,x)

lemma mem_range_weilFin (b : LocalArc P Q) (x) :
    x ∈ Set.range b.weilFin ↔ P.genuineLocFin x ∈ Set.range b.a.map := by
  obtain ⟨w,x⟩ := x
  obtain ⟨z,rfl⟩ := P.proj_surjective w
  rw [P.genuineLocFin_proj, ← b.mem_range_mapFin]
  constructor
  · rintro ⟨⟨y,u⟩,h⟩
    obtain ⟨a,ha⟩ : z ∈ b.mapW.toMonoidHom.range := by
      rw [b.range_mapW]
      exact ⟨y, congrArg Prod.fst h⟩
    exact ⟨(a,x), Prod.ext ha rfl⟩
  · rintro ⟨⟨y,u⟩,h⟩
    refine ⟨(Q.proj y,x), Prod.ext ?_ rfl⟩
    exact (b.proj_mapW y).symm.trans (congrArg P.proj (congrArg Prod.fst h))

end LocalArc

namespace MotionArc

open RepresentationTheory.Langlands

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [FullLocalMoveArch K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  (a : MotionArc K ι ι')
  {v : InfinitePlace F} (P : Prolong K ι v)
  (Q : ∀ w : {w : InfinitePlace E // w.comap a.f.base = v}, Prolong K ι' w.1)
  (b : ∀ w, LocalArc P (Q w)) (h : ∀ w, (b w).a.f.base = a.f.base)

omit [FullLocalMoveArch K] in
theorem mackey_locInf_strict (hb : ∀ w, (b w).StrictArch) :
    MackeyCondition a.map.toMonoidHom P.locInf.toMonoidHom
      (fun w => (Q w).locInf.toMonoidHom)
      (fun w => (LocalWeil.map (b w).g (b w).continuous).toMonoidHom)
      (fun w => (b w).rep a (h w)) := by
  refine a.mackey_of_presentations P Q ?_ ?_ b h _ _ _ P.range_locInf
    (fun w x => (hb w x).symm)
    (fun w x => ((hb w).mem_range x).mpr)
  · exact fun _ _ e => Subtype.ext (Place.infinite.inj e)
  · rintro (_|_) e <;> first | exact ⟨⟨_,Place.infinite.inj e⟩,rfl⟩ | cases e

include h in
theorem mackey_locInf :
    ∃ r, MackeyCondition a.map.toMonoidHom P.locInf.toMonoidHom
      (fun w => (Q w).locInf.toMonoidHom)
      (fun w => (LocalWeil.map (b w).g (b w).continuous).toMonoidHom) r := by
  choose c hc hf hg using fun w => (b w).exists_strictArch
  have he (w) : (c w).a.f.base = a.f.base := by rw [hf, h]
  simp only [← fun w => (c w).map_congr (hg w)]
  exact ⟨_, a.mackey_locInf_strict P Q c he hc⟩

theorem restrict_locInf {w : InfinitePlace E} (R : Prolong K ι' w) (c : LocalArc P R)
    (hc : c.a.f.base = a.f.base) :
    ∃ r, ∀ x, P.locInf ((LocalWeil.map c.g c.continuous) x) * r = r * a.map (R.locInf x) := by
  obtain ⟨d,hd,hf,hg⟩ := c.exists_strictArch
  have he : d.a.f.base = a.f.base := by rw [hf, hc]
  exact ⟨d.rep a he, fun x => by
    rw [← d.map_congr hg, ← hd, LocalArc.rep_mul_map]⟩

end

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K] [GenuineWeil K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  (a : MotionArc K ι ι')
  {v : FinPlace F} (P : Prolong K ι v)
  (Q : ∀ w : v.Fiber a.f.base, Prolong K ι' w.1)
  (b : ∀ w, LocalArc P (Q w)) (h : ∀ w, (b w).a.f.base = a.f.base)

theorem mackey_genuineLocFin_strict (hb : ∀ w, (b w).StrictFinite) :
    MackeyCondition a.map.toMonoidHom P.genuineLocFin.toMonoidHom
      (fun w => (Q w).genuineLocFin.toMonoidHom)
      (fun w => (b w).weilFin.toMonoidHom)
      (fun w => (b w).rep a (h w)) := by
  refine a.mackey_of_presentations P Q ?_ ?_ b h _ _ _ P.range_genuineLocFin
    (fun w x => (hb w).genuine x)
    (fun w x => ((b w).mem_range_weilFin x).mpr)
  · exact fun _ _ e => Subtype.ext (Place.finite.inj e)
  · rintro (_|_) e <;> first | exact ⟨⟨_,Place.finite.inj e⟩,rfl⟩ | cases e

include h in
theorem mackey_genuineLocFin :
    ∃ r, MackeyCondition a.map.toMonoidHom P.genuineLocFin.toMonoidHom
      (fun w => (Q w).genuineLocFin.toMonoidHom)
      (fun w => (b w).weilFin.toMonoidHom) r := by
  choose c hc hf hg hm using fun w => (b w).exists_strictFinite
  have he (w) : (c w).a.f.base = a.f.base := by rw [hf, h]
  simp only [← fun w => (c w).weilFin_congr (hg w)]
  exact ⟨_, a.mackey_genuineLocFin_strict P Q c he hc⟩

theorem restrict_genuineLocFin {w : FinPlace E} (R : Prolong K ι' w) (c : LocalArc P R)
    (hc : c.a.f.base = a.f.base) :
    ∃ r, ∀ x, P.genuineLocFin (c.weilFin x) * r = r * a.map (R.genuineLocFin x) := by
  obtain ⟨d,hd,hf,hg,-⟩ := c.exists_strictFinite
  have he : d.a.f.base = a.f.base := by rw [hf, hc]
  exact ⟨d.rep a he, fun x => by
    rw [← d.weilFin_congr hg, hd.genuine, LocalArc.rep_mul_map]⟩

end
