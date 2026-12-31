module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-! # Perfection of the marked spaces -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}


lemma Lat.proj_pt (x : Lat p n (core p A)) :
    (lat p k n).map (core.proj p A) x.pt = (lat.eta p k n).app x :=
  (Lat.onPerfect p k n).proj_point x

lemma lat.back_le {x y : lat p k n (core p A)}
    (h : (lat p k n).map (core.proj p A) x ≤ (lat p k n).map (core.proj p A) y) :
    ZLocal A fun φ => (lat ..).map (core.map p φ) x ≤ (lat ..).map (core.map p φ) y := by
  refine ((le_def ..).mp h).bind ?_
  rintro B φ ⟨u,v,ex,ey,h⟩
  erw [← Lat.proj_pt, ← map_comp, ← core.map_proj, map_comp] at ex ey
  refine ((PerfectLocal.back_eq p ex).and (PerfectLocal.back_eq p ey)).mono ?_
  rintro C ψ ⟨g,k⟩
  rw [core.map_comp, map_comp, map_comp, ← g, ← k]
  exact map_le _ (Lat.pt_le.mpr h)

lemma latSpace.back_le [Finite E] {x y : latSpace p k n E (core p A)}
    (h : (latSpace ..).map (core.proj p A) x ≤ (latSpace ..).map (core.proj p A) y) :
    ZLocal A fun φ => (latSpace ..).map (core.map p φ) x ≤ (latSpace ..).map (core.map p φ) y :=
  ZLocal.all fun i => lat.back_le (h i)



namespace latSpace

lemma back_within [Finite E] {x y : latSpace p k n E (core p A)} {a}
    (h : Within a ((latSpace ..).map (core.proj p A) x) ((latSpace ..).map (core.proj p A) y)) :
    ZLocal A fun φ => Within a ((latSpace ..).map (core.map p φ) x)
      ((latSpace ..).map (core.map p φ) y) := by
  obtain ⟨h,g⟩ := h
  rw [← (shrinkHom_map _).shrink] at h g
  refine ((back_le h).and (back_le g)).mono ?_
  rintro B φ ⟨h,g⟩
  rw [(shrinkHom_map _).shrink] at h g
  exact ⟨h,g⟩

lemma commens_local {x y : latSpace p k n E A}
    (h : ZLocal A fun φ => Commens ((latSpace ..).map φ x) ((latSpace ..).map φ y)) :
    Commens x y := by
  obtain ⟨ι,_,s,hs,w⟩ := finite_cover fun q => (h q).exists_away
  choose a ha using w
  obtain ⟨b,hb⟩ := (Set.finite_range a).bddAbove
  refine ⟨b, within_local fun q => ?_⟩
  obtain ⟨i,hi⟩ := hs q
  refine Near.of_away hi fun φ => ?_
  rw [map_comp,map_comp]
  exact ((ha i).map (shrinkHom_map _)).mono (hb (Set.mem_range_self i))

end latSpace

lemma zariski_saturated {X : Space k} [Zariski X] (S : Subsp X) (h : S.Saturated) :
    Zariski S.space := by
  have : ZariskiSep S.space := ⟨fun h => Subtype.ext (LocEq.eq (h.mono fun _ e => congrArg Subtype.val e))⟩
  apply Zariski.mk'

  intro A U hg f
  obtain ⟨x,hx⟩ := Zariski.exists_glue U hg (f ≫ S.ι)
  refine ⟨⟨x,h (hg.mono ?_)⟩, fun _ φ he => Subtype.ext (hx φ he)⟩
  intro B φ he
  rw [hx φ he]
  exact (f.app ⟨φ,he⟩).property

variable {σ : Equiv.Perm E} {w : List (Step n E)}

instance : Zariski (marked p k σ w) := by
  refine zariski_saturated _ ?_
  intro A x h
  change ZLocal A (fun φ => IsMarked _ _) at h
  constructor
  · refine LocEq.eq (h.mono fun φ h => ?_)
    rw [← Hom.naturality, ← chain.map_src, ← chain.map_tgt]
    exact h.equation
  · refine latSpace.commens_local (h.mono fun φ h => ?_)
    rw [latSpace.map_std, ← chain.map_tgt]
    exact h.finite


instance [Finite E] : PerfectLocal p (marked p k σ w) := by
  refine Subsp.perfectLocal p _ ?_
  intro A x h
  change IsMarked _ _ at h
  obtain ⟨he,a,ha⟩ := h
  rw [chain.map_src, chain.map_tgt, Hom.naturality] at he
  rw [chain.map_tgt, ← latSpace.map_std (core.proj p A)] at ha
  refine ((PerfectLocal.back_eq p he).and (latSpace.back_within ha)).mono ?_
  rintro B φ ⟨he,ha⟩
  constructor
  · rw [chain.map_src, chain.map_tgt, Hom.naturality]
    exact he
  · rw [chain.map_tgt, ← latSpace.map_std (core.map p φ)]
    exact ⟨_,ha⟩

instance [Finite E] : IsPerfect p (marked p k σ w) := PerfectLocal.isPerfect p

lemma ball_saturated (a : ℕ) : (ball p k n E a).Saturated := by
  intro A x h
  exact latSpace.within_local (h.mono fun φ h => by rw [latSpace.map_std]; exact h)

lemma piece_saturated (a : ℕ) : (marked.piece p k σ w a).Saturated :=
  (ball_saturated _).preimage _

instance (a : ℕ) : Zariski (bounded p k σ w a) :=
  zariski_saturated _ (piece_saturated _)

instance (a : ℕ) : Zariski (ball p k n E a).space :=
  zariski_saturated _ (ball_saturated _)


variable [Finite E]

lemma perfect_ball {X : Space k} [PerfectLocal p X] (f : X ⟶ latSpace p k n E) (a : ℕ) :
    PerfectLocal p ((ball p k n E a).preimage f).space := by
  refine Subsp.perfectLocal p _ ?_
  intro A x h
  change Within a (f.app _) _ at h
  rw [f.naturality, ← latSpace.map_std (core.proj p A)] at h
  refine (latSpace.back_within h).mono fun φ h => ?_
  change Within a (f.app _) _
  rw [f.naturality, ← latSpace.map_std (core.map p φ)]
  exact h

instance (a : ℕ) : PerfectLocal p (bounded p k σ w a) :=
  perfect_ball _ _

instance (a : ℕ) : PerfectLocal p (ball p k n E a).space :=
  perfect_ball (𝟙 _) _

instance (a : ℕ) : IsPerfect p (bounded p k σ w a) := PerfectLocal.isPerfect p

instance (a : ℕ) : IsPerfect p (ball p k n E a).space := PerfectLocal.isPerfect p

end OAI.NumberTheory.Langlands.LatticeModifications
