module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ReadyDesk
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Safe
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Compatible

/-! # Testing desk -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}

section
omit [MulAction R.JAll X]
variable (W ct B ℓ)

/-- Meter tests taken at realized points with readings. -/
structure Glimpse where
  site : X
  framed : C.Framed
  v : F.Vec σ
  has : W.has framed v site
  read : Fin d → ℝ
  see : ∃ p ∈ B, ∃ f, p.point f = ct.pt ℓ framed v ∧ p.sight f = read

def glass : Meter (Glimpse B ct W ℓ) d where
  read := Glimpse.read
  le_one x i := by
    obtain ⟨p,_,f,_,e⟩ := x.see
    rw [← e]
    exact F.lustre.le_one _

/-- Infimum over tests, including stop. -/
def profile (u : X → ℝ) (m : ℝ) : (Fin d → ℝ) → ℝ :=
  (glass B ct W ℓ).F (fun x => u x.site) m

end

/-- Context for running tests. -/
structure Workshop (W : World C σ X) (ct : Y.Activation r C) (P : Y.Spar)
    (Z : Set (Y.space F.ring)) (B : Set (Face H)) (N : Cone d)
    (ℓ : D.Stone) (m : ℝ) (u : X → ℝ) : Prop extends Desk P Z B N where
  world : W.Valid
  compat : W.Compatible ct P
  loc : W.Local ct Z ℓ m u

namespace Workshop
open Set MulOpposite

variable (k : Workshop W ct P Z B N ℓ m u)
include k

lemma bounded : BddBelow (range fun x : Glimpse B ct W ℓ => u x.site) :=
  BddBelow.mono (by rintro _ ⟨_,rfl⟩; exact mem_range_self _) k.loc.below

lemma stop (t) : profile B ct W ℓ u m t ≤ m :=
  (glass ..).stop k.bounded ..

lemma tube (j : R.JAll) {x y v} (hw : W.has y v x) (hx : u (j • x) < m) :
    ct.pt (op j • ℓ) y v ∈ Z :=
  ct.pt_smul .. ▸ k.loc.located (k.world.has_smul hw _) hx

lemma lower (j : R.JAll) {x y v} (hw : W.has y v x)
    {p : Face H} (hp : p ∈ B) {f} (e : p.point f = ct.pt (op j • ℓ) y v)
    {t} (pass : ∀ i, p.sight f i ≤ Real.exp (-t i)) :
    profile B ct W ℓ u m t ≤ u (j • x) := by
  have he : p.point f = ct.pt ℓ (j • y) v := by rw [ct.pt_smul,e]
  let g : Glimpse B ct W ℓ :=
    ⟨_,_,_,k.world.has_smul hw j,_,p,hp,f,he,rfl⟩
  exact (glass ..).F_le k.bounded (x := g) m pass

lemma lower_zero (x) : profile B ct W ℓ u m 0 ≤ u x := by
  rcases lt_or_ge (u x) m with h|h
  · obtain ⟨y,v,hw⟩ := k.loc.realized x h
    obtain ⟨p,hp,f,e⟩ := k.here (k.loc.located hw h)
    simpa using k.lower 1 hw hp (by simpa using e) (t := 0)
      (fun i => by simpa [Face.sight] using F.lustre.le_one (p.values f i))
  exact (k.stop _).trans h

lemma twin_frames (j : R.JAll)
    {x y v y' v'} (hw : W.has y v x) (hw' : W.has y' v' x) (hx : u (j • x) < m)
    {p q : Face H} (hp : p ∈ B) (hq : q ∈ B)
    {f g} (hf : p.point f = ct.pt (op j • ℓ) y v) (hg : q.point g = ct.pt (op j • ℓ) y' v') :
    p.Twin q N f g F.lustre.shade := by
  obtain ⟨a,ha⟩ := Scene.Framed.exists_act
    ((k.world.eq hw).symm.trans (k.world.eq hw'))
  obtain ⟨b,h,rfl⟩ := (C.clutch ct.scene).changeActor_surj a
  refine k.toDesk.twin hp hq (by rw [hg]; exact k.tube _ hw' hx)
    (a := Shape.Actor.lower le_top b) ?_
  rw [hf,hg]
  exact k.compat _ hw hw' h ha

lemma twin_orig {x y v y' v'} (hw : W.has y v x) (hw' : W.has y' v' x) (hx : u x < m)
    {p q : Face H} (hp : p ∈ B) (hq : q ∈ B)
    {f g} (hf : p.point f = ct.pt ℓ y v) (hg : q.point g = ct.pt ℓ y' v') :
    p.Twin q N f g F.lustre.shade :=
  k.twin_frames 1 hw hw' (by simpa) hp hq (by simpa) (by simpa)


lemma pass_any {i t} (ht : N.Level i t) {x : Glimpse B ct W ℓ}
    (pass : (glass ..).Pass t x) (low : u x.site < m)
    {q} (hq : q ∈ B) (j : R.JAll) {f g v}
    (e : q.point f = ct.pt (op j • ℓ) g v) (hw : W.has g v (j⁻¹ • x.site)) :
    ∀ i, q.sight f i ≤ Real.exp (-t i) := by
  have h := k.world.has_smul hw j
  rw [smul_inv_smul] at h
  obtain ⟨p,hp,a,ha,b⟩ := x.see
  exact (k.twin_orig x.has h low hp hq ha (by rwa [ct.pt_smul])).pass ht (by rw [b]; exact pass)

lemma tight_any {t} (ht : N.Level d t) {x : Glimpse B ct W ℓ}
    (tight : (glass ..).Tight t x) (low : u x.site < m)
    {q} (hq : q ∈ B) (j : R.JAll) {f g v}
    (e : q.point f = ct.pt (op j • ℓ) g v) (hw : W.has g v (j⁻¹ • x.site)) :
    ∀ i, q.sight f i = Real.exp (-t i) := by
  have h := k.world.has_smul hw j
  rw [smul_inv_smul] at h
  obtain ⟨p,hp,a,ha,b⟩ := x.see
  exact (k.twin_orig x.has h low hp hq ha (by rwa [ct.pt_smul])).tight ht (by rw [b]; exact tight)

end Workshop
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
