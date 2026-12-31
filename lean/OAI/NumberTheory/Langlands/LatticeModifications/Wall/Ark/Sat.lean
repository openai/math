module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Brine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Hold

/-! Completing a selected root to a background, from agreement of its
generic score with that of a backdrop over a smaller field. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space Set Shape

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Special O} {A B : R.Alg}

variable {C : R.Alg}

/-- Map notation taking a bundled algebra map. -/
def smap (f : A ⟶ B) (x : S.Score A) : S.Score B := x.map f.hom.toRingHom

lemma smap_comp (f : A ⟶ B) (g : B ⟶ C) (x : S.Score A) :
    smap (f ≫ g) x = smap g (smap f x) :=
  x.map_comp _ _

lemma smap_strings (f : A ⟶ B) (x : S.Score A) :
    (smap f x).strings = x.strings.map f.hom.toRingHom := x.strings_map _

variable (H : Hold Y) {D E : CFF.FunctionField R.k}
  {U : Finset D.Places} {T : Finset E.Places}

private lemma staple (b : Backdrop S D U) (f : D.Gen ⟶ E.Gen)
    (x : RootPt Y E.Gen) (hx : Selected H x) (e : x.score = smap f b.generic)
    (v : E.Places) : ∃ z : RootPt Y (E.Loc v), Selected H z ∧ Rel x (z.map (E.locGen v)) := by
  obtain ⟨w,g,h⟩ := carry f v
  let c : Badge S (E.Loc v) := (smap g (b.sat w)).badge
  have hh : x.score.strings = (c.map (E.locGen v)).score.strings := by
    rw [e,c.score_map,Score.badge_score]
    change _ = (smap (E.locGen v) _).strings
    rw [← smap_comp,h,smap_comp,smap_strings,smap_strings f]
    exact congrArg _ (b.compat w).symm
  obtain ⟨z,hz,-,p⟩ := extend H (E.Loc v) E.Gen c x hx hh
  exact ⟨z,hz,p⟩

lemma sat (b : Backdrop S D U) (f : D.Gen ⟶ E.Gen)
    (x : RootPt Y (E.Reg T)) (hx : Selected H x)
    (e : smap (E.regGen T) x.score = smap f b.generic) :
    ∃ g : BG Y E T, g.main = x ∧ H.d ∈ g.event H.r := by
  let y := x.map (E.regGen _)
  have hy : y.score = smap f b.generic := (x.score_map _).trans e
  have all (v : E.Places) : ∃ (z : RootPt Y (E.Loc v)) (a : S.Actor ⊤ E.Gen), ∃ h : a.Fits 0,
      Selected H z ∧ y.act a h = z.map (E.locGen v) ∧
      ∀ hv : v ∉ T, x.map (E.regLoc hv) = z ∧ a = 1 := by
    by_cases h : v ∉ T
    · refine ⟨x.map (E.regLoc h),1,Actor.fits_one _,hx.map _,?_,fun _ => ⟨rfl,rfl⟩⟩
      rw [RootPt.act_one,← RootPt.map_comp]; rfl
    obtain ⟨z,hz,a,ha,m⟩ := staple H b f y (hx.map _) hy v
    exact ⟨z,a,ha,hz,m,fun hv => False.elim (h hv)⟩
  unfold smap at e
  choose z a ha m using all
  refine ⟨{
    main := x
    sat := z
    seam := a
    fits := ha
    compat := fun v => (m v).2.1
    off := fun v hv => ((m v).2.2 hv).1
    seam_off := fun v hv => ((m v).2.2 hv).2
    temper := e.symm ▸ temperCarry f b.temper
    balanced := e.symm ▸ balanceCarry f b.balanced
  },rfl,hx.event,mem_iInter₂.mpr fun v _ => (m v).1.event⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
