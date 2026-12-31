module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Plow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Overfly

/-!
# Perturbed-arrow transport along a canal leg
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Model Ordnance Portico Canal

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {N : Precision S} {U : Space R.k}
  {M : Model O T} {M' : Model O' T'} {src : U ⟶ M.space} {s : M.FlexLift N}
  {A : R.Alg}
  {L : Layer S} {H : Model L T} {V : Space R.k} {v : V ⟶ H.space} {z : H.FlexLift N}

lemma Layer.Drives.lower {L} (f : O.Map L) {q} {x y : O.space A} {a}
    (h : O.Drives q x y a) :
    L.Drives q (f.map.app x) (f.map.app y) (Actor.lower f.le a) := by
  obtain ⟨_,_,rfl⟩ := h
  rw [f.lift]
  exact ⟨_,_,rfl⟩

variable [LandAPI S] [ChartedAPI R.k]

lemma Portico.Shift.glide (σ : Shift H v M src) (vh : H.Valid) (vm : M.Valid)
    {q} {x y : H.space A} {a} (h : z.Stirs q x y a) :
    s.Stirs q (σ.map.map.app x) (σ.map.map.app y) (Actor.lower σ.equivariant.le a) := by
  obtain ⟨e,g,rfl,rfl⟩ := h
  rw [z.equivariant_any s _ vh vm σ.unit]
  exact ⟨e,_,by rw [shift_base _ σ.unit],rfl⟩

variable {I : S.inputs ⟶ S'.inputs} {n : ℕ}

def Portico.Tiller.swivel {P : Portico M M' src} (t : P.Tiller I s)
    (σ : Shift H v M src) (vh : H.Valid) (vm : M.Valid)
    (i : n ≤ O'.level) :
    ((ebb n P i).pre σ).Tiller I z :=
  t.derivative σ (ENat.natCast_le_natCast.mpr i) (σ.glide vh vm)
    (fun h => Layer.Drives.lower (O'.forgetPlain i) h)
    (fun _ => rfl)

def Portico.Tiller.pre {P : Portico M M' src} (t : P.Tiller I s)
    (σ : Shift H v M src) (vh : H.Valid) (vm : M.Valid) :
    (P.pre σ).Tiller I z :=
  t.derivative σ le_rfl (σ.glide vh vm)
    (fun h => by rw [Actor.lower_refl]; exact h)
    (fun _ => by rw [Actor.lower_refl]; rfl)

def Portico.Reflects.sail [LiningAPI R]
    {P : Arch M (.plain S' O'.level) T' src} {Q : Portico H M' v}
    {σ : Shift H v M src} (h : Q.Reflects P σ)
    (vh : H.Valid) (vm : M.Valid) (vo : O'.Valid)
    (t : P.Tiller I s) :
    Q.Tiller I z :=
  (t.pre σ vh vm).upgrade vo h.tgt h.actor

namespace Canal

/-- On a portico move with provenance `Helm`, a tiller on the high
arch supplies a tiller. The relation is the pull of the original relation:
compute the target actor at plain level n, then lower it
(`Tiller.induces`). -/
def Helm.rudder [LiningAPI R] {D : Setting R}
    {P : Arch M (.plain S' n) T' src} {Q : Portico H M' v}
    {σ : Shift H v M src} {dot : Bows S S'} {p : Scan D L.reed} {q : Scan D O'.reed}
    (h : Helm P Q σ dot p q) (vh : H.Valid) (vm : M.Valid) (vo : O'.Valid)
    (t : P.Tiller I s) :
    Q.Tiller I z :=
  (t.swivel σ vh vm h.deep).upgrade vo h.reflects.tgt h.reflects.actor

end Canal
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
