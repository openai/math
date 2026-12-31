module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Scaffold

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Ordnance.ChartBook
open AG Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
  {b : A.ChartBook σ}

namespace Scaffold

abbrev Table (b : A.ChartBook σ) := {X : A.Rig // b.shelf.Active X}
abbrev Paper (x : Table b) := (b.q x.val).desk

def Turn {X Y : A.Rig} (y : b.shelf.Active Y)
    (h : (b.q X).desk.Hom (b.q Y).desk) : Prop :=
  ∃ f : X.Arrow Y, ∃ g : (b.q X).Map (b.q Y), ∃ p : g.Good,
    g.base = .id ∧ g.fee = f.transplant.fee ∧ p.deskHom y.healthy = h

lemma turn_id {X : A.Rig} (x : b.shelf.Active X) : Turn x (.id _) := by
  refine ⟨.refl _, .id _, Counter.Map.good_id,rfl,?_,Counter.Map.deskHom_id _⟩
  rw [Rig.Arrow.transplant_refl]
  rfl

lemma Turn.comp {X Y Z : A.Rig} {y : b.shelf.Active Y} {z : b.shelf.Active Z}
    {h : (b.q X).desk.Hom (b.q Y).desk} {i : (b.q Y).desk.Hom (b.q Z).desk}
    (t : Turn z i) (s : Turn y h) : Turn z (i.comp h) := by
  obtain ⟨f,g,p,g₁,g₂,rfl⟩ := s
  obtain ⟨j,k,u,k₁,k₂,rfl⟩ := t
  refine ⟨f.trans j,k.comp g,u.comp p,?_,?_,u.deskHom_comp p _ _⟩
  · simp [k₁,g₁]
  · rw [Counter.Map.comp_fee,k₂,g₂,Rig.Arrow.transplant_trans]; rfl


lemma Turn.top {X Y : A.Rig} {y : b.shelf.Active Y}
    {h : (b.q X).desk.Hom (b.q Y).desk} (t : Turn y h) :
    h.depth (b.q X).desk.top = (b.q Y).desk.top := by
  obtain ⟨f,g,p,-,e,rfl⟩ := t
  exact p.depth_scalar y.healthy (by rw [e]; exact f.scalar)

lemma Turn.uniq {X Y : A.Rig} {y : b.shelf.Active Y}
    {h i : (b.q X).desk.Hom (b.q Y).desk}
    (a : A.bunker.Policy) (u : Turn y h) (v : Turn y i) : h = i := by
  obtain ⟨f,g,p,b,e,rfl⟩ := u
  obtain ⟨j,k,t,c,d,rfl⟩ := v
  have : g = k := Counter.Map.ext (b.trans c.symm) (by rw [e,d,a.uniq f.move j.move])
  subst k
  rfl

lemma turns (s : b.Scaffold) {X : A.Rig} (x : b.shelf.Active X) :
    ∀ᶠ Y : A.Rig in atTop, ∀ y : b.shelf.Active Y,
      ∃ h : (b.q X).desk.Hom (b.q Y).desk, Turn y h := by
  filter_upwards [s.runs x, eventually_ge_atTop X] with Y r le y
  obtain ⟨f⟩ := le
  obtain ⟨l,-,e⟩ := r y f
  exact ⟨_,f,l.map,l.good,l.base,e,rfl⟩


lemma split_after (a : A.bunker.Policy) {X : A.Rig} {r t : VDivR X.farm.param}
    (r' : VDivR.Eff r) (t' : VDivR.Eff t) :
    ∀ᶠ Y : A.Rig in atTop, ∀ f : X.Arrow Y, f.transplant.Parts r t := by
  obtain ⟨Z,_,⟨g,rfl⟩,c,d,e,c',d',e',u,v,k⟩ := a.split X r' t'
  change A.Rig at Z
  change VDivR Z.farm.param at c d e
  change g.transplant.fee r = c+d at u
  change g.transplant.fee t = c+e at v
  filter_upwards [eventually_ge_atTop (α:=A.Rig) Z] with Y le f
  obtain ⟨h⟩ := le
  rw [a.uniq f.move (g.trans h).move,Rig.Arrow.transplant_trans]
  have p : h.transplant.OK := (a.transfer h.move).toOK
  refine ⟨_,_,_,p.eff c',p.eff d',p.eff e',?_,?_,?_⟩
  · simp [u]
  · simp [v]
  · rw [p.supp d',p.supp e']
    exact k.preimage _

def station (s : b.Scaffold) (a : A.bunker.Policy) : Desk.Station where
  I := Table b
  desk := Paper
  sharp i := i.property.healthy.sharp
  hop {i j} := Turn j.property
  id i := turn_id i.property
  comp := Turn.comp
  top := Turn.top
  split i d e := by
    have := s.ample
    obtain ⟨Y,y,t,u⟩ := (s.active.and ((s.turns i.property).and (split_after a (X:=i.val)
      ((b.q _).costs.eff d) ((b.q _).costs.eff e)))).exists
    obtain ⟨h,v⟩ := t y
    refine ⟨⟨Y,y⟩,h,v,?_⟩
    obtain ⟨f,g,p,-,r,rfl⟩ := v
    exact p.strip_split y.healthy (a.day Y).sees r (u f)


/-- Binary localization with arbitrary finite buffers
for every script, on passing high enough in the chamber.
-/
theorem dice (sc : b.Scaffold) (a : A.bunker.Policy)
    {X : A.Rig} (x : b.shelf.Active X) {s} (h : (b.q X).desk.Sound s) (n : ℕ) :
    ∀ᶠ Y : A.Rig in atTop, ∀ (y : b.shelf.Active Y)
      (f : X.Arrow Y) (g : (b.q X).Map (b.q Y)) (p : g.Good),
      g.base = .id → g.fee = f.transplant.fee →
        (b.q Y).desk.Diced ((p.deskHom y.healthy).script s) n [] s.length := by
  obtain ⟨⟨Z,z⟩,j,u,v⟩ := (station sc a).dice ⟨X,x⟩ h n
  change (b.q X).desk.Hom (b.q Z).desk at j
  change Turn z j at u
  filter_upwards [sc.turns z] with Y e y f g p i k
  obtain ⟨w,t⟩ := e y
  have q : Turn y (p.deskHom y.healthy) := ⟨f,g,p,i,k,rfl⟩
  rw [Turn.uniq a q (t.comp u), Desk.Hom.script_comp]
  exact w.diced t.top v

theorem roll (sc : b.Scaffold) (a : A.bunker.Policy)
    {X : A.Rig} (x : b.shelf.Active X) {s} (h : (b.q X).desk.Sound s) (n : ℕ) :
    ∃ (Y : A.Rig) (y : b.shelf.Active Y)
      (k : (b.quote X x).Leg (b.quote Y y) Eq LinearMap.id),
      (b.q Y).desk.Diced (k.hom.script s) n [] s.length := by
  have := sc.ample
  obtain ⟨Y,y,r,⟨f⟩,u⟩ := (sc.active.and ((sc.runs x).and
    ((eventually_ge_atTop X).and (sc.dice a x h n)))).exists
  obtain ⟨k,-,e⟩ := r y f
  exact ⟨Y,y,k,u y f _ k.good k.base e⟩

end Scaffold
end Wall.Ordnance.ChartBook
end OAI.NumberTheory.Langlands.LatticeModifications
