module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Optic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic

/-!
# Yearwise reductions in air
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Classical


def Lamp.Shade.empty {B : Bench} {p q : Lamp B} : p.Shade q where
  incl := {
    obj := fun _ => 0
    map := fun _ => 0
    map_aid := by simp [Mor.aid_zero]
    map_seq := by simp
    map_add := by simp
  }
  reduce := fun _ => 0

lemma Lamp.Shade.empty_exact {B : Bench} {p q : Lamp B} :
    (empty (p := p) (q := q)).incl.Exact := by
  intros _ _ _ _ _ _
  change ShortExactA (0 : Mor (0 : p.C) 0) (0 : Mor _ (0 : p.C))
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ =>
    ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩,
    fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

abbrev Bulbs {I : Type} (B : I → Bench) := ∀ i, Lamp (B i)

variable {I : Type} {B : I → Bench} {p q : Bulbs B} {U : UFrame I}

abbrev films (p : Bulbs B) := fun i => (p i).film

abbrev Curtain (p q : Bulbs B) := ∀ i, (p i).Shade (q i)

namespace Curtain

def Down (S : Curtain p q) (U : UFrame I) : Prop := ∀ᶠ i in U.f, (S i).Sound


def clean (S : Curtain p q) : Curtain p q :=
  fun i => if (S i).Sound then S i else .empty

namespace Down

variable {S : Curtain p q} (h : S.Down U)
include h

lemma clean_eventually : ∀ᶠ i in U.f, S.clean i = S i :=
  h.mono (fun _ a => ite_eq_left a)

lemma cleaned : S.clean.Down U :=
  (h.and h.clean_eventually).mono (fun _ a => a.2.symm ▸ a.1)


@[instance_reducible]
def annual (h : S.Down U) : AnnualRelay U (films q) U (films p) 1 where
  index := id
  year i := (S.clean i).incl
  exact i := by
    rw [clean]
    split
    · exact ‹(S i).Sound›.exact
    · exact Lamp.Shade.empty_exact
  short := h.cleaned.mono (fun _ a X _ => a.kills X)
  nonneg := zero_le_one
  scale X c t := by
    rw [one_mul]
    exact (tendsto_congr' (h.cleaned.mono (fun _ a => a.ν_incl _))).mpr t

variable [Serre.Available.{0}]

abbrev bridge (h : S.Down U) := h.annual.relay

abbrev wire (U : UFrame I) (p : Bulbs B) (X : ∀ i, (B i).N) :=
  (haze U (films p)).fuse.obj (fun i => (p i).eval (X i))

abbrev line (U : UFrame I) (p : Bulbs B) {X Y : ∀ i, (B i).N}
    (f : ∀ i, (B i).Arr (X i) (Y i)) : Mor (wire U p X) (wire U p Y) :=
  (haze U (films p)).fuse.map (fun i => (p i).eye.map (f i))

/-- Reduction in air on ambient wires. -/
def drain (h : S.Down U) (X) :
    Mor (wire U p X) (h.bridge.af (wire U q X)) :=
  (haze U (films p)).fuse.map fun i => (S.clean i).reduce (X i)

variable {X Y : ∀ i, (B i).N}

lemma epic : (h.drain X).Epic :=
  Fog.map_epic _ (h.cleaned.mono (fun _ c => c.epic _))

lemma ker : (h.drain X).ker = ((haze U (films p)).depth _).range := by
  erw [drain, Fog.depth_obj, ← Fuse.cut_ker, ← Fuse.cut_range]
  exact Fog.cut_congr _ (h.cleaned.mono (fun _ c => c.ker _))

lemma natural (f : ∀ i, (B i).Arr (X i) (Y i)) :
    h.drain X ≫ₐ h.bridge.af.map (line U q f) = line U p f ≫ₐ h.drain Y := by
  unfold bridge line
  erw [AnnualRelay.map, drain, drain, ← Fuse.map_seq, ← Fuse.map_seq]
  exact Fog.map_congr _ (h.cleaned.mono (fun _ c => (c.natural _).symm))

lemma optic {H K : I → Heart} {L : LightPath (films q) H} {M : LightPath (films p) K}
    {x y} {s : Sq (wire U q X) (L.beam U x)} {t : Sq (wire U p X) (M.beam U y)}
    (hi : s.hi = ⊤) (lo : s.lo = ⊥) (high : t.hi = ⊤)
    (low : t.lo = ((haze U (films p)).depth _).range) :
    h.bridge.Optic L M s t (h.drain X) :=
  ⟨h.epic,
   by rw [hi,high,AF.sub_top,Mor.pull_top],
   by rw [lo,low,AF.sub_bot,Mor.pull_bot,h.ker]⟩

variable (clear : ∀ i x, (q i).τ.app x = 0) (fac : ∀ i, (q i).factor = 1)

abbrev α (h : S.Down U) (clear : ∀ i x, (q i).τ.app x = 0) (fac : ∀ i, (q i).factor = 1) :=
  h.bridge.step (clearPath (films q) clear fac) (amberPath (films p))

lemma scales : (h.α clear fac).Scales 1 :=
  h.bridge.step_scales _ _ h.annual.scales

end Down
end Curtain

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
