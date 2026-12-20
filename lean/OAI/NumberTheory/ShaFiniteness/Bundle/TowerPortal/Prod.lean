module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Has

import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Relink

/-! Binary product of tower links. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : x ⟶ₜ y}

variable [D.Strict]

theorem exists_prod (l : S.TLink X x) (m : S.TLink Y y) :
    ∃ k : S.TLink (fun i => X i ×ₜ Y i) (x ×ₜ y),
      k.root = (fun i => (l.root i).prod (m.root i)) ∧
      k.Maps l (fun i => (X i).fst (Y i)) (x.fst y) ∧
      k.Maps m (fun i => (X i).snd (Y i)) (x.snd y) ∧
      l.Maps k (fun i => (X i).inl (Y i)) (x.inl y) ∧
      m.Maps k (fun i => (X i).inr (Y i)) (x.inr y) := by
  have fit : s.FitsTower (fun i => X i ×ₜ Y i) := by
    refine (l.fits.add m.fits).congr fun i => ?_
    rw [← mul_add]
    congr 1
    unfold Tower.rank
    rw [← add_div, ← vol_prod]
    rfl
  obtain ⟨z, n, r⟩ := S.hasTowerRoot fit (fun i => (l.root i).prod (m.root i))
  have b : n.Bound (fun i => (l.root i).prod (m.root i)) := r ▸ n.bound_root
  let f := n.map l (fun i => (X i).fst (Y i))
  let g := n.map m (fun i => (X i).snd (Y i))
  let p := l.map n (fun i => (X i).inl (Y i))
  let q := m.map n (fun i => (X i).inr (Y i))

  have F : n.Maps l (fun i => (X i).fst (Y i)) f :=
    (bounded_of_sends b l.bound_root (.of_forall fun _ _ h => h.1)).maps
  have G : n.Maps m (fun i => (X i).snd (Y i)) g :=
    (bounded_of_sends b m.bound_root (.of_forall fun _ _ h => h.2)).maps
  have P : l.Maps n (fun i => (X i).inl (Y i)) p :=
    (bounded_of_sends l.bound_root b (.of_forall fun _ _ h => ⟨h, Lat.zero_mem _⟩)).maps
  have Q : m.Maps n (fun i => (X i).inr (Y i)) q :=
    (bounded_of_sends m.bound_root b (.of_forall fun _ _ h => ⟨Lat.zero_mem _, h⟩)).maps
  have iden := ((P.comp F).add (Q.comp G)).eq n.maps_id (.of_forall fun i =>
    Tower.Hom.ext fun _ => Prod.ext (add_zero _) (zero_add _))
  have fp (a) : f (p a) = a :=
    DFunLike.congr_fun ((F.comp P).eq l.maps_id (.of_forall fun _ => rfl)) a
  have gq (a) : g (q a) = a :=
    DFunLike.congr_fun ((G.comp Q).eq m.maps_id (.of_forall fun _ => rfl)) a
  have fq (a) : f (q a) = 0 :=
    DFunLike.congr_fun ((F.comp Q).eq (m.maps_zero l) (.of_forall fun _ => rfl)) a
  have gp (a) : g (p a) = 0 :=
    DFunLike.congr_fun ((G.comp P).eq (l.maps_zero m) (.of_forall fun _ => rfl)) a

  let e : z ≅ₜ x ×ₜ y := {
    hom := f.prod g
    inv := p.comp (x.fst y) + q.comp (x.snd y)
    left a := DFunLike.congr_fun iden a
    right a := by simp [fp, gq, fq, gp]
  }
  obtain ⟨k, w, j, j'⟩ := n.exists_relink e
  have ep : e.hom.comp p = x.inl y := Tower.Hom.ext fun _ => Prod.ext (fp _) (gp _)
  have eq : e.hom.comp q = x.inr y := Tower.Hom.ext fun _ => Prod.ext (fq _) (gq _)
  have fe : f.comp e.inv = x.fst y := Tower.Hom.ext fun a => congrArg Prod.fst (e.right a)
  have ge : g.comp e.inv = x.snd y := Tower.Hom.ext fun a => congrArg Prod.snd (e.right a)
  refine ⟨k, w.trans r, ?_⟩
  rw [← fe, ← ge, ← ep, ← eq]
  exact ⟨F.comp j', G.comp j', j.comp P, j.comp Q⟩

variable (l m)

/-- Product of tower links; the projections and inclusions transfer. -/
def prod : S.TLink (fun i => X i ×ₜ Y i) (x ×ₜ y) := (l.exists_prod m).choose

@[simp] theorem prod_root : (l.prod m).root = (fun i => (l.root i).prod (m.root i)) :=
  (l.exists_prod m).choose_spec.1

theorem maps_fst : (l.prod m).Maps l (fun i => (X i).fst (Y i)) (x.fst y) :=
  (l.exists_prod m).choose_spec.2.1

theorem maps_snd : (l.prod m).Maps m (fun i => (X i).snd (Y i)) (x.snd y) :=
  (l.exists_prod m).choose_spec.2.2.1

theorem maps_inl : l.Maps (l.prod m) (fun i => (X i).inl (Y i)) (x.inl y) :=
  (l.exists_prod m).choose_spec.2.2.2.1

theorem maps_inr : m.Maps (l.prod m) (fun i => (X i).inr (Y i)) (x.inr y) :=
  (l.exists_prod m).choose_spec.2.2.2.2

theorem sub_prod (U : X.Subs) (V : Y.Subs) :
    (l.prod m).sub (fun i => (U i).prod (V i)) = (l.sub U).prod (m.sub V) := by
  let W := fun i => (U i).prod (V i)
  let R := (l.prod m).sub W
  have f : (x.fst y).Carries R (l.sub U) :=
    (l.maps_fst m).carries (.of_forall fun _ _ h => h.1)
  have g : (x.snd y).Carries R (m.sub V) :=
    (l.maps_snd m).carries (.of_forall fun _ _ h => h.2)

  have p : (x.inl y).Carries (l.sub U) R :=
    (l.maps_inl m).carries (.of_forall fun _ _ h => ⟨h, Tower.Sub.zero_mem _⟩)
  have q : (x.inr y).Carries (m.sub V) R :=
    (l.maps_inr m).carries (.of_forall fun _ _ h => ⟨Tower.Sub.zero_mem _, h⟩)
  refine le_antisymm (fun _ h => ⟨f h, g h⟩) ?_
  intro z hz
  have ez : z = x.inl y z.1 + x.inr y z.2 := (Prod.ext (add_zero _) (zero_add _)).symm
  rw [ez]
  exact R.add_mem (p hz.1) (q hz.2)

variable {l m}

private theorem down_prod {H : Stage} {N : H.Motion} {x y : Tower N} (L : x.Lat) (K : y.Lat) (t : ℝ) :
    (L.prod K).down t = (L.down t).prod (K.down t) := by
  ext z
  obtain ⟨u, rfl⟩ := ((x ×ₜ y).roll t).surjective z
  rw [Lat.roll_mem_down, Lat.mem_prod, Lat.mem_prod]
  exact (and_congr Lat.roll_mem_down Lat.roll_mem_down).symm

theorem Bound.prod (h : l.Bound L) (k : m.Bound A) :
    (l.prod m).Bound (fun i => (L i).prod (A i)) := by
  rw [Bound, prod_root]

  constructor
  · obtain ⟨t, a, b⟩ := (h.root_near.upper.and k.root_near.upper).exists
    use t
    filter_upwards [a, b] with i u v
    rw [down_prod]
    exact fun _ h => ⟨u h.1, v h.2⟩
  · obtain ⟨t, a, b⟩ := (h.root_near.lower.and k.root_near.lower).exists
    use t
    filter_upwards [a, b] with i u v
    rw [down_prod]
    exact fun _ h => ⟨u h.1, v h.2⟩

theorem Join.prod (h : l.Join L L') (k : m.Join A A') :
    (l.prod m).Join (fun i => (L i).prod (A i)) (L'.prod A') := by
  let R := (l.prod m).lat (fun i => (L i).prod (A i))
  have j := (h.bound.prod k.bound).join
  suffices R = L'.prod A' from this ▸ j
  have f := (l.maps_fst m).sends j h (.of_forall fun _ _ z => z.1)
  have g := (l.maps_snd m).sends j k (.of_forall fun _ _ z => z.2)
  have p := (l.maps_inl m).sends h j (.of_forall fun _ _ z => ⟨z, Lat.zero_mem _⟩)
  have q := (l.maps_inr m).sends k j (.of_forall fun _ _ z => ⟨Lat.zero_mem _, z⟩)
  refine le_antisymm (fun _ hz => ⟨f hz, g hz⟩) ?_
  intro z hz
  have ez : z = x.inl y z.1 + x.inr y z.2 := (Prod.ext (add_zero _) (zero_add _)).symm
  rw [ez]
  exact R.add_mem (p hz.1) (q hz.2)

theorem Maps.prod {g : X.Arrow Z} {g' : x ⟶ₜ z}
    (p : l.Maps m f f') (q : l.Maps n g g') :
    l.Maps (m.prod n) (fun i => (f i).prod (g i)) (f'.prod g') := by
  have e : f'.prod g' = (y.inl z).comp f' + (y.inr z).comp g' :=
    Tower.Hom.ext fun _ => (Prod.ext (add_zero _) (zero_add _)).symm
  rw [e]
  exact (((m.maps_inl n).comp p).add ((m.maps_inr n).comp q)).congr
    (.of_forall fun _ => Tower.Hom.ext fun _ => Prod.ext (add_zero _) (zero_add _))

theorem Maps.prodMap {U : TowerFam M} {u : Tower N} {k : S.TLink U u}
    {g : Z.Arrow U} {g' : z ⟶ₜ u}
    (p : l.Maps m f f') (q : n.Maps k g g') :
    (l.prod n).Maps (m.prod k) (fun i => (f i).prodMap (g i)) (f'.prodMap g') :=
  (p.comp (l.maps_fst n)).prod (q.comp (l.maps_snd n))

end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness
