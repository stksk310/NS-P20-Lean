module

public import P20.Midpoint.Compare

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}

theorem Frame.dax (g : S.Frame a x i j k) : a≠x := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact dax

theorem Frame.dai (g : S.Frame a x i j k) : a≠i := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact dai

theorem Frame.daj (g : S.Frame a x i j k) : a≠j := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact daj

theorem Frame.dak (g : S.Frame a x i j k) : a≠k := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact dak

theorem Frame.dxi (g : S.Frame a x i j k) : x≠i := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact dxi

theorem Frame.dxj (g : S.Frame a x i j k) : x≠j := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact dxj

theorem Frame.dxk (g : S.Frame a x i j k) : x≠k := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact dxk

theorem Frame.dij (g : S.Frame a x i j k) : i≠j := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact dij

theorem Frame.dik (g : S.Frame a x i j k) : i≠k := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact dik

theorem Frame.djk (g : S.Frame a x i j k) : j≠k := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  exact djk

end P20.NS
