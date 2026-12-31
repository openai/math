module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Responsive

/-!
# Basin and cold patches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology


structure Spring (S : Scheme) (d : Draft) (p : Delta) (T : Tray) (F : Face) : Prop where
  sub : F ⊆ S.shape
  responsive : S.Responsive d T (p.R + 2*p.H) p.C p.ε p.ξ p.t
  calendar : Calendar T F
  high : 1 + S.shape.card * p.R ≤ p.H
  aux : ∃ q ∈ T, S.lit q.name = false ∧ p.n ≤ q.draft.n ∧ ∀ z ∈ T, q.zoom ≤ z.zoom

namespace Spring

variable {S : Scheme} {d : Draft} {T : Tray} {F : Face} {p : Delta}
variable (g : Spring S d p T F)

include g

lemma legible : S.Legible d T := g.responsive.legible

variable {X A B : Tokens} {s : ℕ} {t : Token}
variable (h : Balloon T F s t p.R X) (a : Stow T s t X A)

include h a

lemma tow (n : A.Nonempty) :
    Nonempty (Tow p T F S.arity s t.pay (S.tint s) (S.cell d A)) := by
  obtain ⟨_,_,_,r,f,k,c,l,u,m⟩ := g.responsive.charges g.sub h.active a.toBill n
  exact ⟨_,_,_,f,fun _ _ => congr_fun r _,c,u,l,k,m,g.legible.below h a⟩

lemma pool (v : Tow p T F S.arity s t.pay (S.tint s) (S.cell d A)) :
    v.Pool X.pay :=
  have k := g.legible.appends h a g.sub
  ⟨⟨k.face,k.disj,k.grains⟩,h.hit,h.bound.mono p.covers.1⟩

lemma geometry :
    (S.base d A).face ⊆ S.tint s ∧ UpTo p.C (S.base d A) := by
  rcases A.eq_empty_or_nonempty with rfl | n
  · rw [S.base_empty]
    simp [Badges.face,UpTo,width,Badges.width,p.cpos.le]
  · obtain ⟨v⟩ := g.tow h a n
    exact ⟨face_sub (v.fee.width_base ▸ fun _ k => ite_eq_right k),v.upto⟩

lemma basin (b : Stow T s t X B) (j : Disjoint A B)
    (v : Tow p T F S.arity s t.pay (S.tint s) (S.cell d B)) :
    v.Pool (S.base d (X ∪ A)) := by
  rw [S.base_union,S.base_plain _ h.plain]
  obtain ⟨x,y⟩ := g.geometry h a
  refine ⟨(g.pool h b v).toFresh.union
    ⟨x,S.base_disjoint d j,fun _ m => Scheme.clean m⟩,
    h.hit.add (g.legible.below h a), ?_⟩
  exact (h.bound.union y (g.legible.appends h a g.sub).disj).mono p.covers.2.2.2

omit a

lemma palette {q} (m : q ∈ T) :
    X.pay ⊆ q.draft.palette := by
  rw [←h.base]
  intro _ z
  obtain ⟨_,x,z⟩ := mem_biUnion.mp z
  obtain ⟨k,y⟩ := g.legible.names.listed (h.valid x)
  have n := g.calendar.palette k m
    (by rw [g.legible.draft _ k,g.legible.draft _ m]) _ y.mem
  exact n (mem_union_left _ z)

lemma tower_le : (tower X.pay : ℝ) ≤ p.H := by
  rw [tower_width (h.face.trans g.sub)]
  apply le_trans _ g.high
  rw [← nsmul_eq_mul, ←sum_const]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => h.bound _)

omit g h in
lemma dry {q : Ticket} {i} :
    Fresh (S.tint s) (S.cell d A) (patch (S.tint s) q X.pay i) where
  face := subset_of_eq patch_face
  disj := by
    apply disjoint_left.mpr
    intro _ x y
    obtain ⟨_,_,y⟩ := mem_biUnion.mp y
    obtain ⟨_,_,e⟩ := mem_image.mp x
    obtain ⟨_,_,_,_,k⟩ := Stroke.paid_core y
    cases Request.badge_injective (e.trans k)
  grains _ m := by
    apply disjoint_left.mpr
    intro _ x y
    obtain ⟨_,_,e⟩ := mem_image.mp x
    obtain ⟨_,_,m⟩ := mem_biUnion.mp m
    obtain ⟨_,_,_,_,_,k⟩ := Stroke.core (Stroke.grains_sub m y)
    cases Request.badge_injective (e.trans k)

omit g in
lemma mem : t ∈ T.kit.tokens := by
  obtain ⟨_,x,e⟩ := mem_image.mp h.hit.mem
  exact Token.pay_injective e ▸ h.valid x

include a

lemma spout (v : Tow p T F S.arity s t.pay (S.tint s) (S.cell d A)) :
    ∃ j, v.Spout X.pay j ∧ ∀ i, ice S T (j i) := by
  have x := g.pool h a v
  obtain ⟨q,m,o,n,z⟩ := g.aux
  let j (i : Fin p.n) := patch (S.tint s) q X.pay i
  have k (i) : j i ⊆ T.badges := patch_sub m
    (by rw [g.legible.shape _ m]; exact filter_subset ..)
    (g.palette h m) (i.isLt.trans_le n)
  have w (i) : Disjoint X.pay (j i) :=
    (h.base ▸ patch_disjoint)
  refine ⟨j,⟨x,?_,fun _ => patch_face,fun _ => dry,w,
    fun _ _ n => patch_pairs (fun e => n (Fin.ext e)), ?_,g.tower_le h⟩, ?_⟩
  · intro i
    have r := z _ (g.legible.names.listed (mem h)).1
    refine ⟨k i,?_,fun _ => patch_lag g.legible.names m r⟩
    intro b y
    have d : b.slot ∈ (j i).slots := mem_image_of_mem _ y
    rw [←slots_face,show (j i).face = S.tint s from patch_face,
      v.fee.slots,mem_singleton] at d
    exact d.trans h.hit.slot.symm
  · intro i; rw [width_union (w i)]
    exact patch_width x.face
  · intro i
    refine ⟨k i,?_⟩
    rintro ⟨b,y,l⟩
    have lit : S.lit b.lane = true := by
      clear * - l
      tauto
    obtain ⟨_,_,rfl⟩ := mem_image.mp y
    cases o.symm.trans lit

end Spring

end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
