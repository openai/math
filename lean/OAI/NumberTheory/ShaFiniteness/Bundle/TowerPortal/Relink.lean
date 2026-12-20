module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.IsoLat
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Post
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Extend

/-! Relinking through a tower isomorphism. -/

noncomputable section
open Filter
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

/-- Variant using `down 0`. -/
public theorem maps_of_down_peek (h : l.Join L L') (k : m.Join A A')
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i))
    (p' : f'.Sends L' A')
    (e : ∀ t, (l.window (h.down 0) (h.down t)).map (m.window (k.down 0) (k.down t))
      (f.peek _ _ _ _) = f'.peek _ _ _ _) :
    l.Maps m f f' := by
  apply maps_of_peek h k p p'
  intro t
  suffices ∀ S0 S1 D0 D1 (i : l.Join S0 S1) (j : m.Join D0 D1),
      S0 = L → S1 = L' → D0 = A → D1 = A' →
      (l.window i (h.down t)).map (m.window j (k.down t)) (f.peek _ _ _ _) = f'.peek _ _ _ _ →
      (l.window h (h.down t)).map (m.window k (k.down t)) (f.peek _ _ _ _) = f'.peek _ _ _ _ from
    this _ _ _ _ (h.down 0) (k.down 0) (by simp) (by simp) (by simp) (by simp) (e t)
  rintro _ _ _ _ _ _ rfl rfl rfl rfl v; exact v

omit [D.Strict] in
private theorem win_iso (e : x ≅ₜ y) (L K : x.Lat) (A B : y.Lat)
    (h : e.lat L = A) (k : e.lat K = B) :
    ∃ d : L.window K ≅ₒ A.window B, d.hom = e.hom.peek L K A B := by
  subst A; subst B
  rw [Tower.Hom.peek_eq (e.sends _) (e.sends _)]
  refine ⟨⟨_, e.win_injective L K, ?_⟩, rfl⟩
  intro z
  obtain ⟨⟨v, hv⟩, rfl⟩ := (e.lat L).cls_surj _ z
  obtain ⟨u, rfl⟩ := e.bijective.2 v
  exact ⟨_, Tower.Hom.win_cls _ _ _ ⟨u, (e.apply_mem_lat ..).mp hv⟩⟩

public theorem exists_relink (l : S.TLink X x) (e : x ≅ₜ y) :
    ∃ k : S.TLink X y, k.root = l.root ∧
      l.Maps k (fun i => (X i).id) e.hom ∧ k.Maps l (fun i => (X i).id) e.inv := by
  let R := l.lat l.root
  have h := l.join_root
  choose d hd using fun a b => win_iso e _ _ _ _ (e.lat_down R a) (e.lat_down R b)
  let G : S.Grid l.root (e.lat R) := {
    cell := fun a b => (l.window (h.down a) (h.down b)).relink (d a b)
    resonant := by
      intro t a b c v ha hb z
      obtain ⟨w, rfl⟩ := (d a b).surjective z
      erw [S.post_relink]

      erw [l.resonant _ _ _ _ t (.of_forall fun i => (l.root i).down_down_le ha)
                             (.of_forall fun i => (l.root i).down_down_le hb)]
      erw [← Obj.Iso.hom_apply, hd, ← Obj.Iso.hom_apply, hd]
      have hs := (e.sends R).down
      exact (Tower.Hom.peek_square (hs _) (hs _) (hs _) (hs _) t
        (R.down_down_le ha) (R.down_down_le hb)
        ((e.lat R).down_down_le ha) ((e.lat R).down_down_le hb) w).symm
  }
  obtain ⟨k, q, r, w⟩ := G.extend
  have fwd : l.Maps k (fun i => (X i).id) e.hom := by
    apply maps_of_down_peek h q (.of_forall fun _ => .id) (e.sends R)
    intro t
    rw [w]
    erw [← hd]
    exact (congrArg _ (funext fun i => Lat.peek_id _ _)).trans
      ((l.window (h.down 0) (h.down t)).map_relink (d 0 t))
  refine ⟨k, r, fwd, ?_⟩

  have b : k.Bounded l (fun i => (X i).id) :=
    bounded_of_sends q.bound h.bound (.of_forall fun _ => .id)
  have eq := (fwd.comp b.maps).eq k.maps_id (.of_forall fun _ => rfl)
  have eq' : k.map l (fun i => (X i).id) = e.inv := Tower.Hom.ext fun z =>
    e.bijective.1 ((DFunLike.congr_fun eq z).trans (e.right z).symm)
  exact maps_iff.mpr ⟨b, eq'⟩

end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness
