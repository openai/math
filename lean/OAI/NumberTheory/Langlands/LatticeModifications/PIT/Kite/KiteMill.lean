module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor

/-!
# Year-local kite manufacture

A Mill is a provider uniform across all stations and machines, depending
only on local data. This permits arbitrary reshuffling and flattening.
It doesn't look at the lamp or pad or even face. Of Kit it sees only the
ordering keys.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

namespace Kite

variable {B : Bench}

def rubber (m : Marker) (aux : B.N) : Pkt B.N Grade :=
  .single ⟨deg m.word,aux⟩

structure Model (B : Bench) (R : Graded B.N Grade) (a b : Pkt B.N Grade) where
  mid : Pkt B.N Grade
  left : Pkt B.N Grade
  right : Pkt B.N Grade
  la : Mat R B.A a left
  lm : Mat R B.A mid left
  rb : Mat R B.A b right
  rm : Mat R B.A mid right

structure Mill where
  make (B : Bench) (R : Graded B.N Grade) (m n : Marker) (x y : B.N)
    (earlier : Bool) (s : Scale) (r : B.S.Region) :
    Model B R (rubber m x) (rubber n y)

variable {I : Type} {M : Machine I}

@[instance_reducible]
def Mill.provider (f : Mill) (s : Station I) (M : Machine I) : Provider M := fun a b r =>
  let m i := f.make _ (M.R i) (a.mark i) (b.mark i) (a.aux i) (b.aux i)
    (decide ((s.K i).key (a.mark i).addr ≤ (s.K i).key (b.mark i).addr)) (s.s i) (r i)
  ⟨fun i => (m i).mid, fun i => (m i).left, fun i => (m i).right,
   fun i => (m i).la, fun i => (m i).lm, fun i => (m i).rb, fun i => (m i).rm⟩

def Mill.Operates (f : Mill) :=
  ∀ {I} {M : Machine I} {s : Station I} {p : Lamps M},
    Aboard s p → Anchor s p (f.provider s M)

end Kite

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
