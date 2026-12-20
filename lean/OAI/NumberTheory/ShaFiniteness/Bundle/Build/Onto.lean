module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Dense

/-!
# Images by maps onto a lattice
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower


namespace Tower.Hom
variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable {f : T ⟶ₜ S} {L : T.Lat} {N : S.Lat}

namespace Onto
variable (h : f.Onto L N)
include h

variable {U : T.Sub}

omit h in
private theorem mem_subImage_iff (hk : ∀ x, f x = 0 → x ∈ U) (x) :
    f x ∈ U.sg.map f.toAdd ↔ x ∈ U := by
  constructor
  · rintro ⟨y,hy,e : f y = f x⟩
    simpa using U.add_mem (hk (x-y) (by simp [e])) hy
  exact fun hx => ⟨x,hx,rfl⟩

def subImage (h : f.Onto L N) (hk : ∀ x, f x = 0 → x ∈ U) : S.Sub where
  sg := U.sg.map f.toAdd
  adm a b := by
    obtain ⟨s,hs⟩ := ((S.tail a).ev_le_down N).exists
    obtain ⟨c,hc⟩ := (L.down s).upper
    refine (U.adm.project ((Reads.see a b).pre f.safe) c).congr (fun z => ?_)
    constructor
    · rintro ⟨x,hx,_,e⟩; exact ⟨_, ⟨x,hx,rfl⟩,e⟩
    rintro ⟨⟨y,hy⟩,hu,e⟩
    obtain ⟨x,hx,rfl⟩ := (h.down s).lift _ (hs hy)
    exact ⟨⟨x,hc hx⟩,(mem_subImage_iff hk x).mp hu,hy,e⟩
  closed y hy := by
    obtain ⟨x,rfl⟩ := h.surjective y
    refine (mem_subImage_iff hk x).mpr (U.closed x (fun a => ?_))
    obtain ⟨s,hs⟩ := (L.ev_down_le (T.tail a)).exists
    obtain ⟨b,hb⟩ := (N.down s).lower
    obtain ⟨z,hz,e⟩ := hy b
    obtain ⟨d,hd,k⟩ := (h.down s).lift _ (hb e)
    exact ⟨x-d,(mem_subImage_iff hk _).mp (by simpa [k] using hz),by simpa using hs hd⟩
  rolls := by
    rintro s _ ⟨x,hx,rfl⟩
    exact ⟨_, U.rolls s hx, f.map_roll ..⟩

theorem mem_subImage (hk : ∀ x, f x = 0 → x ∈ U) (x) :
    f x ∈ h.subImage hk ↔ x ∈ U :=
  mem_subImage_iff hk x

end Onto
end Tower.Hom
end OAI.NumberTheory.ShaFiniteness
