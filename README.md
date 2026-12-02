# GTA San Andreas - TXD Texture Studio

### TXD Texture Dictionary Viewer & Editor
### V16 Performance Edition

GTA SA TXD Texture Studio is a desktop application designed to inspect, preview, export, and edit texture dictionaries used in Grand Theft Auto: San Andreas.

The application provides a graphical environment for managing multiple TXD files, viewing their textures, replacing existing textures, adding new textures, and managing texture information.

It is designed with an emphasis on texture compatibility, original texture properties, data integrity, and safe file editing.

## About This Project

This is an independently developed personal software project.

I developed this application based on my own interest in desktop software development, game asset management, texture formats, and Grand Theft Auto modding tools.

It was not developed as a university assignment or academic research project.

## Current Features

### TXD File Management
- Load multiple GTA San Andreas TXD files.
- Browse loaded TXD dictionaries.
- Display texture collections.
- Switch between supported viewing modes.
- View individual texture information.
- Display texture dimensions and mipmap information.

### Texture Preview
- Texture gallery view.
- Texture card view.
- Individual texture viewing.
- Texture preview generation.
- Preview caching for improved performance.
- Background texture loading and preview processing.

### Texture Exporting
- Export individual textures.
- Export textures as PNG.
- Export textures as DDS.
- Select a custom export directory.
- Maintain export operation logs.
- View relevant texture information before exporting.

### Texture Editing
- Replace existing textures using supported image formats.
- Add new textures to TXD dictionaries.
- Rename existing textures.
- Delete selected textures.
- Manage texture collections.
- Handle texture modifications through Edit Mode.

Supported replacement image formats include:

- PNG
- JPG
- JPEG
- BMP
- TGA
- WebP
- TIFF

### Texture Format Handling

The application includes support for selected RenderWare texture formats.

Implemented compression and pixel format handling includes:

- DXT1
- DXT3
- DXT5
- Selected uncompressed raster formats.

For supported replacement operations, the application preserves important original texture properties, including:

- Original pixel format.
- Original mipmap count.
- Original texture dimensions.
- Relevant texture header information.

Some unsupported texture formats are restricted to read-only operations.

### Safe Editing & File Protection
- View Mode and Edit Mode.
- Confirmation before destructive operations.
- Automatic dated backups before saving TXD modifications.
- Temporary-file based rebuilding.
- Rebuilt TXD validation.
- Texture count validation.
- Texture settings validation.
- Application logs.
- Export logs.
- Replace operation logs.
- Operation history logging.

### User Interface & Performance
- Modern desktop interface.
- Texture card and gallery layouts.
- Background processing.
- Progress indicators.
- Optimized texture previews.
- Configurable export options.
- Random export naming option.

## Technologies Used
- Python
- Tkinter
- Tkinter ttk
- Pillow (PIL)
- Python Struct Module
- Python Threading
- Python Queue
- ConfigParser
- Python Standard Libraries

### Texture Processing

The application includes custom Python implementations for supported texture decoding and encoding operations, including DXT1, DXT3, and DXT5 handling.

## Installation

Install Pillow:

    pip install pillow

Tkinter is included with many standard Python installations. Make sure it is available in your Python environment.

## Running the Application

    python GTA_SA_TXD_Texture_Studio_V16.py

## Future Enhancements

TXD Texture Studio is an ongoing personal development project.

I plan to improve its texture editing capabilities, expand format compatibility, and introduce more advanced texture management features in future versions.

Potential future improvements include:

- Support for additional RenderWare texture formats.
- Expanded texture format conversion options.
- Advanced batch texture replacement.
- Improved texture property editing.
- More advanced mipmap management.
- Additional texture validation tools.
- Enhanced texture comparison features.
- Better handling of unsupported texture formats.
- Additional export options.
- Improved performance when loading large TXD collections.
- More advanced backup and recovery controls.
- Additional UI customization options.

New texture processing techniques and relevant libraries may also be explored during future development.

These improvements are planned for future versions and should not be considered existing features of V16.

## Disclaimer

This is an independent community-developed utility. It is not affiliated with or endorsed by Rockstar Games or Take-Two Interactive.

Always maintain backups of original game files before performing texture modifications.
