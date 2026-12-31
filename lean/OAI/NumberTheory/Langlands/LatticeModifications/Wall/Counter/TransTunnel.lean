module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Tunnel
import OAI.NumberTheory.Langlands.AG.GD.Transform.EQCTransform

/-! # Composing price tunnels -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG _root_.CategoryTheory Space

section
variable {k : Type} [CommRing k] {X Y Z : Space k} {A : GD X} {B : GD Y} {C : GD Z}
    (r : A.Roof B) (s : B.Roof C)

set_option backward.isDefEq.respectTransparency.types false in
private lemma joins {x : EPicR A} {y : EPicR B} {z : EPicR C}
    (u : EPicR.pull r.forget x = EPicR.pull r.map y)
    (v : EPicR.pull s.forget y = EPicR.pull s.map z) :
    EPicR.pull (r.trans s).forget x = EPicR.pull (r.trans s).map z := by
  let f := (r.trans s).forget.lift (f := r.src) (pb.fst ..) rfl
  let g := (f.trans r.map).lift (pb.snd ..) (pb.condition ..).symm
  have t : GD.Transform (g.trans s.forget) (f.trans r.map) :=
    .ofEq (pb.condition ..).symm rfl
  change EPicR.pull (f.trans r.forget) _ = EPicR.pull (g.trans s.map) _
  rw [EPicR.pull_comp, EPicR.pull_comp, u, ← v,
    ← EPicR.pull_comp, ← EPicR.pull_comp, t.epicR]


private lemma couples {x : Set X.Pt} {y : Set Y.Pt} {z : Set Z.Pt}
    (u : ptMap r.src ⁻¹' x = ptMap r.tgt ⁻¹' y)
    (v : ptMap s.src ⁻¹' y = ptMap s.tgt ⁻¹' z) :
    ptMap (r.trans s).src ⁻¹' x = ptMap (r.trans s).tgt ⁻¹' z := by
  let f := pb.fst r.tgt s.src
  let g := pb.snd r.tgt s.src
  change ptMap (f ≫ r.src) ⁻¹' _ = ptMap (g ≫ s.tgt) ⁻¹' _
  ext p
  rw [Set.mem_preimage,Set.mem_preimage,ptMap_comp,ptMap_comp]
  change ptMap f p ∈ ptMap r.src ⁻¹' x ↔ ptMap g p ∈ ptMap s.tgt ⁻¹' z
  rw [u,← v,Set.mem_preimage,Set.mem_preimage,
    ← ptMap_comp,← ptMap_comp,pb.condition]

private lemma zar (u : ZarSurj r.src) (v : ZarSurj s.src) :
    ZarSurj (r.trans s).src := by
  refine ZarSurj.comp (f:=pb.fst ..) ?_ u
  intro _ x
  refine (v (r.tgt.app x)).mono ?_
  rintro _ φ ⟨y,e⟩
  exact ⟨⟨(_,y), (r.tgt.naturality φ x).trans e.symm⟩,rfl⟩
end

namespace Map

variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
  {σ τ : Type} [Finite σ] [Finite τ] {P : Counter S σ} {Q : Counter T τ}
  {IU : Type} [Fintype IU] [DecidableEq IU] {V : Shape (.mk G IU)}
  {ρ : Type} {Z : Counter V ρ}

public lemma Tunnel.overtake {f : P.Map Q} {g : Q.Map Z} {r s}
    (b : g.Tunnel r) (a : f.Tunnel s) : (g.comp f).Tunnel (r.trans s) where
  zar := Counter.zar r s b.zar a.zar
  nonneg h := by rw [wd_comp]; exact b.nonneg (a.nonneg h)
  rational h := b.rational (a.rational h)
  eff h := b.eff (a.eff h)
  scalar := by
    obtain ⟨c,hc,cx⟩ := a.scalar
    obtain ⟨d,hd,dx⟩ := b.scalar
    exact ⟨c*d,mul_pos hc hd,by simp [cx,dx,mul_smul]⟩
  supp h := couples r s (b.supp (a.eff h)) (a.supp h)
  cl d := joins r s (b.cl _) (a.cl d)
  hor w := by rw [wd_comp]; exact joins r s (b.hor _) (a.hor w)

public lemma id_tunneled {P : Counter S σ} :
    (id P).Tunnel (GD.Roof.refl _) where
  zar _ _ := .of_forall fun _ => ⟨_,rfl⟩
  nonneg h := good_id.nonneg h
  rational h := h
  eff h := h
  scalar := good_id.scalar
  supp _ := rfl
  cl _ := rfl
  hor _ := by rw [wd_id]; rfl

end Map
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
