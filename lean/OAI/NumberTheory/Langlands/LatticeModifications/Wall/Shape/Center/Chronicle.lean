module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Handle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portable
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Toll
public import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts

/-!
# Bare price chronology

Price a coupon in the bare mosaic game via

* a chosen Latch (one per trait and clipping depth index);
* passage from a Rig to its model;
* a selector detecting a given plaque on the exceptional support;
* the resulting Handle, providing an actual vertical stamp.

Chronicles register all Latch choices and calibration targets. Their
well-behavior is purposely *not* baked into the data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S} {c : S.Center}

namespace Latch

variable {T : Trait S} {n : ℕ+}
  {D : Setting R} {O : Layer S}

/-- Detection of a label subset U by a clopen selector v. -/
structure Selects (L : c.Latch T n) (r : Reading D O) (h : L.level ≤ O.level)
    (U : Set D.Stone) (v : Set (L.cloak.Q.twist O.reed h).space.Pt) : Prop where
  clopen : IsClopen v
  stable : (L.cloak.Q.twist O.reed h).gd.Stable v
  test (y : (L.cloak.Q.twist O.reed h).space R.home)
    (b : Badge S R.home) (d : D.Stone) :
    b.White → (L.cloak.Q.twist O.reed h).map.app y = r.pick b.inspector d →
      (ratPt y ∈ v ↔ d ∈ U)

def Stocked (L : c.Latch T n) (A : Ordnance S) : Prop :=
  ∀ U, A.D.Coin U → ∃ (X : A.Rig) (h : L.level ≤ X.O.level) (v : _),
    L.Selects X.r h U v

def Priced (L : c.Latch A.T n) (U : Set A.D.Stone) (X : A.Rig)
    (e : VDivR X.farm.param) : Prop :=
  A.D.Coin U ∧ ∃ (q : X.cell.Over L.M) (v : _) (f : L.cloak.Handle q v),
    L.Selects X.r q.le U v ∧ f.fee = e

variable {P : Layer S}

lemma Selects.swivel {L : c.Latch T n} {r : Reading D O} {h U z}
    (hs : L.Selects r h U z)
    {s : Reading D P} (h' : L.level ≤ P.level) (k : P.reed.Map O.reed)
    (hk : ∀ (b : Badge S R.home) d,
      k.f.app (s.pick b.inspector d) = r.pick b.inspector d) :
    L.Selects s h' U (ptMap (L.cloak.Q.swivel k h' h) ⁻¹' z) where
  clopen := hs.clopen.preimage (continuous_ptMap _)
  stable := hs.stable.preimage (L.cloak.Q.swivel_equivariant k h' h).map
  test y b d w e := by
    rw [Set.mem_preimage,ptMap_ratPt]
    apply hs.test _ _ _ w
    rw [← comp_app,L.cloak.Q.swivel_map,comp_app,e,hk]

lemma Priced.up {L : c.Latch A.T n} {U X e} (hc : L.Priced U X e)
    {Y} (a : X.Arrow Y) : L.Priced U Y (a.transplant.fee e) := by
  obtain ⟨coin,q,z,f,hs,rfl⟩ := hc
  exact ⟨coin,q.trans a.cell,_,f.up a.cell,
    hs.swivel _ _ (fun _ d => a.reads _ d),f.up_fee _⟩

end Latch

structure Chronicle (c : S.Center) where
  form : StencilForm S.dim ((S.Panel → ℝ) × ℝ)
  aperture : ℝ
  Listed : Trait S → ℕ+ → Prop
  latch (T) (n) (h : Listed T n) : c.Latch T n

def Chronicle.market (k : c.Chronicle) : Brocade S where
  form := k.form
  aperture := k.aperture
  Seal _ := Unit
  toll _ := fun C σ h U => c.toll C σ h U
  Prices _ n U X e := ∃ h, (k.latch _ n h).Priced U X e

lemma Chronicle.prices (k : c.Chronicle) (n : ℕ+) (h : k.Listed A.T n)
    (U : Set A.D.Stone) (X : A.Rig) (e) :
    k.market.Prices () n U X e ↔ (k.latch _ _ h).Priced U X e :=
  ⟨fun ⟨_,p⟩ => p,fun p => ⟨h,p⟩⟩

variable {E : Setting R}

lemma Latch.Selects.relabel {D : Setting R} {T : Trait S} {O : Layer S} {n}
    {L : c.Latch T n} {r : Reading D O} {h U z}
    (hs : L.Selects r h U z) (v : E.View D) :
    L.Selects (r.relabel v) h (v.project ⁻¹' U) z where
  clopen := hs.clopen
  stable := hs.stable
  test y b d := hs.test y b (v.project d)

lemma Latch.Priced.relabel {n} {L : c.Latch A.T n} {U X e} (hc : L.Priced U X e)
    (v : E.View A.D) :
    L.Priced (A := A.retitle E) (v.project ⁻¹' U) (X.relabel v) e := by
  obtain ⟨coin,q,z,f,hs,rfl⟩ := hc
  let p : (X.relabel v).cell.Over L.M := ⟨q.map,q.unit,q.equivariant⟩
  exact ⟨coin.relabel v,p,z,⟨f.s,f.part,f.supp⟩,hs.relabel v,rfl⟩

lemma Chronicle.portable (k : c.Chronicle) (A : Ordnance S) (v : E.View A.D) (n) (U) :
    k.market.Portable A v () () n U := by
  rintro X e ⟨h,p⟩
  exact ⟨h,Latch.Priced.relabel p v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
