module

public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Thresh

import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Dart
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Palace
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure

/-!
# Marker-only normals, excluding unused and free companions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory Rialto

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word} {τ : Type}

section
variable {k l : Type} [CommRing k] [CommRing l]

lemma Stamp.bc {z : P.Marker a k} {u : τ → P.Panel} (s : Stamp z u)
    (σ : k →+* l) : Stamp (z.baseChange σ) u := by
  obtain ⟨f,g,e,w,h,v⟩ := s
  refine ⟨f.baseChange σ, g.baseChange σ, ?_, ?_, fun {A} x => @h (restrictAlg σ A) x, ?_⟩
  · exact congrArg (baseChangeFunctor σ).map e
  · exact congrArg (baseChangeFunctor σ).map w
  · intro i
    erw [← yoke_bc, ← Pic.baseChange_pull]
    refine PicGenerated.maps _ ?_ (v i)
    intro j
    erw [Function.comp_apply,yoke_bc]
    exact PicGenerated.line j

open Room

private lemma member {J : Type} (v : J → P.Aux) : Nonempty (pt k ⟶ row v k) := by
  refine ⟨(ptIso k).hom ≫ ofPoint ?_⟩
  intro j
  let p : (Fin (P.dim (v j)+1) → baseAlg k) →ₗ[baseAlg k] baseAlg k := LinearMap.proj 0
  exact ⟨LinearMap.ker p,(HasRank.self _).equiv
    (p.quotKerEquivOfSurjective (fun a => ⟨fun _ => a,rfl⟩)).symm⟩

variable {I J : Type} [Fintype I] [Fintype J] {r : Roster P I J} {g : Parade a k}

set_option backward.isDefEq.respectTransparency.types false in
private lemma marking [CourtAPI] (m : Marking r g) (pos : 0 < dim r.rear)
    (b : τ → I) (spans : FullMark (fun j => (tile r.front k (b j)).pull m.pin)) :
    Stamp (m.marker pos) (Sum.inr ∘ r.front ∘ b) := by
  obtain ⟨s⟩ := member (k := k) r.rear
  let board := m.marker pos
  let sec := prod.lift (𝟙 g.B) (toPt _ ≫ s)
  let e := r.split k
  have bp : pin board ≫ e.hom = prod.map m.pin (𝟙 _) := m.graph_strip
  let G := prod.lift (e.hom ≫ prod.fst) (toPt _ ≫ s) ≫ e.inv
  have gp : G ≫ e.hom = prod.lift (e.hom ≫ prod.fst) (toPt _ ≫ s) := by simp [G]
  refine ⟨prod.fst ≫ sec, G, rfl, ?_, ?_, ?_⟩
  · erw [← cancel_mono e.hom, Category.assoc _ (pin board), bp, Category.assoc _ G, gp]
    ext A x : 1
    refine Prod.ext ?_ rfl
    change _ = ((pin board ≫ e.hom).app x).1
    rw [bp]
    rfl
  · rintro A x ⟨c,h⟩
    have hp : (pin board ≫ e.hom).app c = (G ≫ e.hom).app x := congrArg e.hom.app h
    refine ⟨(c.1,(e.hom.app x).2), app_injective e.hom ?_⟩
    rw [bp,gp] at hp
    change (pin board ≫ e.hom).app _ = _
    rw [bp]
    exact Prod.ext (by have := congrArg Prod.fst hp; exact this) rfl
  · intro i
    change PicGenerated _ (Pic.pull prod.fst (Pic.pull sec (yoke board i).cls))
    refine PicGenerated.maps _ ?_ ((full_gen _).mp spans _)
    intro j
    convert PicGenerated.line j using 1
    change Pic.pull (prod.map m.pin (𝟙 _) ≫ prod.fst) (tile r.front k (b j)).cls = _
    erw [← bp]
    rfl

theorem stamp_marker (m : Marking r g) (pos : 0 < dim r.rear) :
    ∃ z : P.Marker a k,
      (⟨z.C, z.ι⟩ : Σ C, C ⟶ P.castSpace a k) = ⟨_, m.graph⟩ ∧
      Staple z ∧
      ∀ {τ' : Type} (b : τ' → I), FullMark (fun j => (tile r.front k (b j)).pull m.pin) →
        Stamp z (Sum.inr ∘ r.front ∘ b) := by
  have := CourtAPI.proved
  exact ⟨_,rfl,staple_marking m pos,marking m pos⟩

end

variable {k : Type} [Field k] {Y : Space k}

open QC in
private lemma dome {B : Space k} [IsScheme B] {j : Y ⟶ B} {Q : QC B} {e : Q ⟶ unit B}
    (c : Bev.Cuts j e) {d : ℕ} (r : ((pull j).obj Q).HasRank d)
    (f : Y ⟶ Y) (g : B ⟶ B) (w : f ≫ j = j ≫ g)
    (h : ∀ {A} (x : B A), (∃ y, j.app y = g.app x) → ∃ y, j.app y = x) :
    Nonempty ((pull f).obj ((pull j).obj Q) ≅ (pull j).obj Q) := by
  have eq : imageIdeal ((pull g).map e) = imageIdeal e := by
    rw [imageIdeal_pull]
    refine QIdeal.Defines.unique ?_ c.defines
    refine ⟨c.defines.mono, fun x => ?_⟩
    change _ ↔ (imageIdeal e).val (g.app x) = _
    rw [← c.defines.mem]
    refine ⟨?_,h x⟩
    rintro ⟨y,rfl⟩
    exact ⟨_, congrArg (fun a => Space.Hom.app a y) w⟩
  obtain ⟨v,s⟩ := award c.mono eq
  have r' : ((pull (j ≫ g)).obj Q).HasRank d := by rw [← w]; exact r.pull f
  have := isIso_of_app_bijective ((pull j).map v) (fun _ y =>
    ⟨(r' y).injective_of_surjective (r y) (f := v.appL _) (s (j.app y)), s (j.app y)⟩)
  change Nonempty ((pull (f ≫ j)).obj Q ≅ _)
  rw [w]
  have b := asIso ((pull j).map v)
  exact ⟨b⟩

open PowerSeries

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

private lemma steady (M : Bund Y) (f : Y ⟶ Y) (e : (QC.pull f).obj M.obj ≅ M.obj) :
    map (A.pull f).toRingHom (ch M.obj) = ch M.obj := by
  refine PowerSeries.ext fun i => ?_
  rw [coeff_map,ch,coeff_mk]
  exact (chern_pull M.property _ _).symm.trans (chern_iso (M.property.pull f) e i)

private lemma spin (l : Y ⟶ a.velvet k) (f : Y ⟶ Y) (eq : f ≫ l = l) :
    map (A.pull f).toRingHom (pinwheel l) = pinwheel l := by
  have s (b : a.Block) (i j) : map (A.pull f).toRingHom
      (ch (QC.homObj (grade l b i) (grade l b j).obj)) =
      ch (QC.homObj (grade l b i) (grade l b j).obj) := by
    refine steady (Bund.homObj (grade l b i) (grade l b j)) _ ?_
    change (Bund.homObj (grade (f ≫ l) b i) (grade (f ≫ l) b j)).obj ≅ _
    rw [eq]
  simp only [pinwheel,map_prod,map_mul,s]


theorem shrink {z : P.Marker a k} {ι : Type} {idx : P.Panel ≃ ι} {p : Regalia ι}
    [Fintype τ] {u : τ → P.Panel} (t : Stamp z u) (hp : Fits z idx p) :
    ∃ q, Fits z idx q ∧ Tiny (idx ∘ u) q := by
  obtain ⟨f,g,e,w,h,v⟩ := t
  refine pure_cert u _ v hp fun cl => ?_
  obtain ⟨⟨s⟩,eq⟩ := hp.2.2 cl
  have := CourtAPI.proved
  have := (CourtAPI.court (dress_palace (k := k) P)).qp
  obtain ⟨b⟩ := dome s.cuts s.rank f g w h
  let φ := map (A.pull f).toRingHom
  have st : φ (ch s.normal) = ch s.normal := by
    let M : Bund z.C := ⟨_, s.rank.isBundle⟩
    let N : Bund z.C := ⟨s.normal, (QC.HasRank.dual (E := M) s.rank).isBundle⟩
    exact steady N _ (QC.dualIso ((Bund.pull f).obj M) M b)
  have a : φ (shuttle z idx p) = shuttle z idx p := by
    rw [eq s,map_mul,st]
    exact congrArg _ (spin (flags z) f e)
  refine Eq.trans ?_ a
  rw [shuttle,p.map_normal,map_neg,map_one]
  congr 1
  funext i
  simp only [Function.comp_apply,φ,map_mul,map_C,map_X]
  rw [width, Pic.pull_cls]
  exact congrArg (fun x => C x * X) (c1_pull ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
