module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ignition

/-!
# Daylight conditions on a band
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Travel

variable {I : Type} {U : UFrame I} {S : Theme I} {β : TempoBand U} {d e : Deck U} {F G : Face}

namespace Supply.TempoBand

structure Over (β : TempoBand U) (d : Deck U) (F : Face) : Prop extends d.Under F where
  all : β.all d

lemma Over.mono (h : β.Over d F) (i : F ⊆ G) : β.Over d G :=
  ⟨h.toUnder.mono i,h.all⟩

lemma Over.subset (h : β.Over d F) (i : e ⊆ d) (he : e.Nonempty) : β.Over e F :=
  ⟨h.toUnder.subset i he, fun _ m => h.all _ (i m)⟩

lemma Over.widen (h : β.Over d F) {γ : TempoBand U} (le : β ≤ γ) : γ.Over d F :=
  ⟨h.toUnder,fun _ m => le (h.all _ m)⟩

end Supply.TempoBand

namespace Theme.Patch

def Opens (A B : S.Patch) (β : TempoBand U) (F : Face) : Prop :=
  ∀ {d}, β.Over d F → ∀ {m}, A.OK d m → B.OK d m

lemma Up.opens {A B : S.Patch} (h : A.Up B U F) : A.Opens B β F :=
  fun d => h d.toUnder

end Theme.Patch

namespace Emission.Years
variable {K : Ac.{0}} [Tensor K] (x : Years K S)

structure Sunrise (β : TempoBand U) (p : x.Buttons) (s : ℕ → ℕ)
    (A : S.Patch) (F : Face) : Prop where
  nonempty : F.Nonempty
  flux : A.Flux U F
  can {d : Deck U} : β.Over d F → Agenda.Can A.agenda d
  age {d : Deck U} : β.Over d F → ∀ {m}, A.OK d m →
    ∀ {g : Face}, g.Nonempty → d.Covers g → x.Age U p s d g m

variable {P : Type*} [Canvas P] [Preorder P]

structure EraBy (β : TempoBand U) (p : x.Buttons) (s : ℕ → ℕ)
    (a : S.Farm U P) : Prop where
  dawn {z} : a.pal z → x.Sunrise β p s (a.patch z) (shape z)
  shape_mono {z w} : a.pal z → a.pal w → z ≤ w → shape z ⊆ shape w
  up {z w} : a.pal z → a.pal w → z ≤ w → (a.patch z).Opens (a.patch w) β (shape z)
  joined : (a.zone β).Joined

variable {x} {p : x.Buttons} {s : ℕ → ℕ} {A : S.Patch} {a : S.Farm U P}

lemma Sunrise.sub (h : x.Sunrise β p s A F)
    {G : Face} (le : G ⊆ F) (ne : G.Nonempty) : x.Sunrise β p s A G where
  nonempty := ne
  flux d e := h.flux (d.mono le) (e.mono le)
  can d := h.can (d.mono le)
  age d := h.age (d.mono le)

lemma Sunrise.sector (h : x.Sunrise β p s A F) {g : Face} (ng : g.Nonempty) :
    x.EraBy β p s (A.sector U g F) where
  dawn b := h.sub b.2 (ng.mono b.1)
  shape_mono _ _ le := le
  up _ _ _ := by intro d _ m t; exact t
  joined s n e := by
    obtain ⟨z,m⟩ := n
    exact ⟨g,id, ⟨le_rfl,(e z m).1.trans (e z m).2⟩,
      fun _ hm => ⟨e _ hm, le_rfl, (e _ hm).1⟩, monotone_id.monotoneOn _⟩

lemma EraBy.under (h : x.EraBy β p s a) {d z} (l : (a.zone β).Layout d z) :
    β.Over d (shape z) where
  all := l.time
  valid := l.valid
  nonempty := l.top.imp fun _ t => t.1
  shape _ m := by
    obtain ⟨b,p,_,e⟩ := l.small _ m
    rw [← e]
    exact (h.dawn p).nonempty
  sub _ m := by
    obtain ⟨b,p,s,e⟩ := l.small _ m
    rw [← e]
    exact h.shape_mono p l.pal s

lemma EraBy.valid [Theme.GrowLaw] (h : x.EraBy β p s a) : (a.zone β).Valid where
  joined := h.joined
  shape_mono := h.shape_mono
  tempo := β.valid
  mix := β.mix
  equiv := Theme.agree_equivalence
  extend {d z} l Z i e := by
    have u := h.under l
    obtain ⟨m,g,t⟩ := Theme.GrowLaw.extend u.valid u.nonempty
      ((h.dawn l.pal).can u) Z (fun y hy =>
        let ⟨k,_,le,j⟩ := i y hy
        let u' := h.under j.toLayout
        ⟨k,u'.nonempty,(h.up j.pal l.pal le u' j.works).toOK⟩) e
    exact ⟨m,⟨l,g⟩,t⟩

lemma Dawn.sunrise (h : x.Dawn U p s A F) (β : TempoBand U) :
    x.Sunrise β p s A F :=
  ⟨h.nonempty,h.flux,fun d => h.can d.toUnder,fun d => h.age d.toUnder⟩

lemma Era.byBand (h : x.Era U p s a) (β : TempoBand U) :
    x.EraBy β p s a where
  dawn i := (h.dawn i).sunrise β
  shape_mono := h.shape_mono
  up i j l := Theme.Patch.Up.opens (h.up i j l)
  joined := h.joined

end Emission.Years

namespace Emission.Shift
variable {J : Type} {V : UFrame J} {T : Theme J}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {b : U.Branch V} {x : Years K S} {y : Years K T}

structure Lets (k : Shift x b y) (β : TempoBand U) (γ : TempoBand V)
    (A : S.Patch) (B : T.Patch) (F : Face)
    (a : Face → ℝ) : Prop where
  passage {d : Deck U} : β.Over d F → k.cable.Passage b d A B
  rate {d : Deck U} : β.Over d F → ∀ {e : Deck V}, γ.Over e F → d.Sync b.base e →
    ∀ {m n}, A.OK d m → B.OK e n →
    ∀ {g : Face}, g.Nonempty → d.Covers g →
      m.Rate b.reindex n g (a g)

variable {γ : TempoBand V} {k : Shift x b y} {A : S.Patch} {B : T.Patch} {a : Face → ℝ}

lemma Lets.sub (h : k.Lets β γ A B F a) {G : Face} (le : G ⊆ F) : k.Lets β γ A B G a where
  passage d := h.passage (d.mono le)
  rate d _ e := h.rate (d.mono le) (e.mono le)

lemma Lets.of_fuel {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {s : I → Schedule c} {t : J → Schedule c} {q : Fuel} {p : ℕ → ℝ}
    (hs : A.Fueled U q s) (ht : B.Fueled V q t)
    (quo : Schedule.Quotients s b.reindex t F p)
    (pas : ∀ d : Deck U, β.Over d F → k.cable.Passage b d A B) :
    k.Lets β γ A B F (fun g => ∏ i ∈ g.slots, p i) where
  passage h := pas _ h
  rate {_} vd _ ve sy _ _ m n _ _ cover :=
    hs.rate ht (quo.sub (vd.toUnder.covered cover)) ve.valid
      (.of_forall fun j => (sy.tray j).subset)
      ⟨vd.valid,vd.nonempty,cover,m.tray⟩ m n

lemma Goes.lets (h : k.Goes A B F a) (β : TempoBand U) (γ : TempoBand V) :
    k.Lets β γ A B F a where
  passage d := h.passage d.toUnder
  rate d _ e := h.rate d.toUnder e.toUnder

end Emission.Shift
end OAI.NumberTheory.Langlands.LatticeModifications
