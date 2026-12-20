module
public import OAI.NumberTheory.RankCircuits.Backpost.Stows

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena

open NSA Dynamo

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B C : Arena g} {V : A.Obj} {W : B.Obj} {U : C.Obj}

namespace Track

/-- Chain tickets at cost zero, ignoring prices. -/
def hop (s : Track V U) (t : Track U W) : Track V W where
  Ticket x y c := (∃ u a b, s.Ticket x u a ∧ t.Ticket u y b) ∧ c = 0
  nonneg h := h.2.ge
  zero := ⟨⟨_, _, _, s.zero, t.zero⟩,rfl⟩
  shift := by
    rintro _ _ _ ⟨⟨_,_,_,h,k⟩,rfl⟩ z
    exact ⟨⟨_,_,_,h.shift z,k.shift z⟩,rfl⟩
  scale := by
    rintro _ _ _ ⟨⟨_,_,_,h,k⟩,rfl⟩ a p
    exact ⟨⟨_,_,_,h.scale p.le,k.scale p.le⟩,mul_zero _⟩
  add := by
    rintro _ _ _ _ _ _ ⟨⟨_,_,_,h,k⟩,rfl⟩ ⟨⟨_,_,_,h',k'⟩,rfl⟩
    obtain ⟨_,a,_⟩ := s.add h h'
    obtain ⟨_,b,_⟩ := t.add k k'
    exact ⟨0,⟨⟨_,_,_,a,b⟩,rfl⟩,by simp⟩
  sort := by
    rintro _ _ _ _ _ _ ⟨⟨_,_,_,h,k⟩,rfl⟩ ⟨⟨_,_,_,h',k'⟩,rfl⟩
    obtain ⟨_,_,a,b,_⟩ := s.sort h h'
    obtain ⟨_,_,c,d,_⟩ := t.sort k k'
    exact ⟨0,0,⟨⟨_,_,_,a,c⟩,rfl⟩,⟨⟨_,_,_,b,d⟩,rfl⟩,le_rfl⟩
  owe_zero := by
    rintro _ _ _ _ _ _ ⟨⟨_,_,_,h,k⟩,_⟩ ⟨⟨_,_,_,h',k'⟩,_⟩
    exact (h.owe h' _).trans (k.owe k' _)

theorem Ticket.hop {s : Track V U} {t : Track U W} {x u y a b}
    (h : s.Ticket x u a) (k : t.Ticket u y b) : (s.hop t).Link x y :=
  ⟨⟨_,_,_,h,k⟩,rfl⟩

end Track

namespace Tube

variable {t : Tube V W} {L : Loss V} {M : Loss W} {x : V.Pt} {y : W.Pt}

theorem Stows.moreau_cut (h : t.Stows L M) {c} (k : t.Ticket x y c) (b) :
    (∀ u : V.Pt, b ≤ L u + (u.d x)^2/2) ↔ (∀ v : W.Pt, b ≤ M v + (v.d y)^2/2) := by
  simp_rw [← fid_diag .unary]
  exact ⟨fun l => h.symm.return_trip _ (fun _ => k.flip) l, h.return_trip _ (fun _ => k)⟩

variable {s : Tube V U} {t : Tube U W} {i : V.Aut} {j : U.Aut} {k : W.Aut}

theorem hop_couples (h : s.Couples i j) (g : t.Couples j k) (l : (s.hop t.toTrack).Link x y) :
    (s.hop t.toTrack).Link (i x) (k y) := by
  obtain ⟨⟨_,_,_,a,b⟩,_⟩ := l
  exact ((h ..).mpr a).hop ((g ..).mpr b)

theorem hop_cut (h : s.Couples i j) (g' : t.Couples j k) (l : (s.hop t.toTrack).Link x y)
    {r : g.R} (p : 0 ≤ r) (b) :
    (∀ u, b ≤ r * (i u).owe u 0 + (u.d x)^2/2) ↔
      (∀ v, b ≤ r * (k v).owe v 0 + (v.d y)^2/2) := by
  obtain ⟨⟨_,_,_,a,c⟩,_⟩ := l
  simpa [p] using (((s.stows_owe h 0).smul r).moreau_cut a b).trans
    (((t.stows_owe g' 0).smul r).moreau_cut c b)

end Tube
end OAI.NumberTheory.RankCircuits.Arena
