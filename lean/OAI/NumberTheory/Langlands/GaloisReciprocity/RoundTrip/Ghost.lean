module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Return

/-!
# Projection: ghosts, native strip target, and their clearing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {L : ℝ} {f : Fixture L} {t : Terrain}
  {R : Arith} {P : PrimePlaces R} {T : ETape P L}
  {σ : Roster} {v v' : Venue f}


/-- Uniform ranks on every inserted generic evaluation slot, and compatibility with the
radix maps. Needn't be rational or meet any fee budget. -/
structure Ghost (T : ETape P L) where
  piece (w : ℝ) : (T.T w).Cut
  size : ℝ
  rank {w} : 0 ≤ w → rk (piece w) = size * w
  slot (B : Box L) {w} : B.mass < w →
    rk ((T.evG B w).pull (piece w)) = size * B.mass
  rad (p) {u w} : 0 ≤ u → u ≤ w →
    (T.radTG p u w).push (piece w) ≤ piece u

def Ghost.clear (g : Ghost T) :=
  ∀ w, 0 ≤ w → (T.T w).Clear (g.piece w)

def Ghost.listen (g : Ghost T) (x : Glyph t T) (B : t.Frame L) : ℝ :=
  let w := B.val.mass + 1
  rk (x B w ⊓ (T.evG B w).pull (g.piece w)) / B.val.mass

def listen (x : Film v σ t) (g : Ghost x.T)
    (z : σ.V Mat.one) : t.Frame L → ℝ :=
  g.listen (x.g.glyph z)

/-- Native target: all slots resonant; layers represented by ghosts. -/
def Chorus (s : League f t) : Prop :=
  ∀ p : s.Stop, ∃ g : Note p.D → Ghost p.b.T,
    Resonant (fun B z a => listen p.b.full (g a) z B)

/-- Clearing vertically translates frames (and normalizes tape). -/
def Clears (x : Film v σ t) (y : Film v' σ t) : Prop :=
  ∃ e : Ultrafilter ℕ, ∃ move : ℕ → t.Frame L → t.Frame L,
    (∀ n B, (move n B).val.band = B.val.band.shift n) ∧
    ∀ g : Ghost x.T, ∃ h : Ghost y.T, h.clear ∧
      ∀ B z, Tendsto (fun n => listen x g z (move n B)) e (𝓝 (listen y h z B))

def Clearing (s : League f t) : Prop :=
  ∀ {v}, s.Member v → ∀ {σ} (x : Film v σ t), x.Hot → x.mass = 1 →
    ∃ v', ∃ y : Film v' σ t,
      s.Member v' ∧ y.Hot ∧ y.mass = 1 ∧ x.Record ⊆ y.Record ∧ Clears x y

def Heard (f : Fixture L) (t : Terrain) : Prop :=
  ∀ {v : Venue f} {D : Desk t} (x : Film v D.roster t), x.Hot → x.mass = 1 →
    ∀ g : Note D → Ghost x.T, (∀ a, (g a).clear) →
    ∃ y : Film v (Encore D) t, y.Hot ∧ y.pull Roster.inl = x ∧
      ∀ B z a, strip y B z a = listen x (g a) z B

variable {D : Desk t}

theorem Echo.down {z : Strip D} {l : Ultrafilter ℤ} {n : ℕ} {a b : ℝ}
    (h : Echo z l (a-n) (b-n)) : Echo z (l.map (· - n)) a b := by
  obtain ⟨q,hq,u⟩ := h
  refine ⟨q,hq,?_⟩
  intro x g hg
  rw [Ultrafilter.coe_map, tendsto_map'_iff]
  have h := u x g hg
  rw [sub_sub_sub_cancel_right] at h
  refine h.congr (fun m => ?_)
  have e : Fwd.primesIn t.good (a-n) (b-n) m = Fwd.primesIn t.good a b (m-n) := by
    ext p
    simp only [Fwd.mem_primesIn, Set.mem_Ioo, Int.cast_sub, Int.cast_natCast,
      sub_lt_iff_lt_add, lt_sub_iff_add_lt]
    constructor <;> rintro ⟨hp,h₁,h₂⟩ <;> refine ⟨hp,?_,?_⟩ <;> linarith
  rw [e]
  rfl

theorem Resonant.clears {z z' : t.Frame L → Strip D} (h : Resonant z)
    {e : Ultrafilter ℕ} {move : ℕ → t.Frame L → t.Frame L}
    (hm : ∀ n B, (move n B).val.band = B.val.band.shift n)
    (hz : ∀ B x a, Tendsto (fun n => z (move n B) x a) e (𝓝 (z' B x a))) :
    Resonant z' := by
  obtain ⟨l,hl,he⟩ := h
  refine ⟨e.bind (fun n => l.map (· - n)), ?_, fun B => ultra (fun n => ?_) e (hz B)⟩
  · intro a ha
    change ∀ᶠ n : ℕ in e, {m : ℤ | m - n ∈ a} ∈ (l : Filter ℤ)
    apply Eventually.of_forall
    intro n
    apply hl
    obtain ⟨k,hk⟩ := eventually_atTop.mp ha
    exact eventually_atTop.mpr ⟨k+n,fun m h => hk _ (by omega)⟩
  · apply Echo.down
    have k := he (move n B)
    rw [hm] at k
    simpa [neg_add_eq_sub] using k

theorem refrain {s : League f t} (c : Chorus s) (w : Clearing s) (h : Heard f t) :
    Refrain s := by
  intro p
  obtain ⟨g,hg⟩ := c p
  obtain ⟨v,x,m,hx,h1,xp,e,move,hm,key⟩ := w p.member p.b.full (p.b.hot _) p.b.unit
  choose g' hg' hh using fun a => key (g a)
  obtain ⟨y,hy,r,k⟩ := h (D := p.D) x hx h1 g' hg'
  refine ⟨v,y,m,hy,by rwa [r], Resonant.clears (D := p.D) hg (e := e) hm ?_⟩
  intro B z a
  rw [k]
  exact hh a B z

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
